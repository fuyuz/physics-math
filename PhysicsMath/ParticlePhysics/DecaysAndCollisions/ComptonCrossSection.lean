module

public import PhysicsMath.Mathematics.WindowIntegrals
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.ComptonFrame
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.ComptonShift
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.TwoBodyPhaseSpace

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

/-- The window of the cosine `comptonCos` in the invariant `y = p·k'`. -/
private theorem comptonCos_mem_Icc_iff {m x y c₁ c₂ : ℝ} (hm : 0 < m) (hx : 0 < x) (hy : 0 < y)
    (h1 : c₁ ≤ 1) (h2 : c₂ ≤ 1) :
    comptonCos m x y ∈ Icc c₁ c₂ ↔ comptonY m x c₁ ≤ y ∧ y ≤ comptonY m x c₂ := by
  have key : ∀ c, c ≤ 1 → (c ≤ comptonCos m x y ↔ comptonY m x c ≤ y) ∧
      (comptonCos m x y ≤ c ↔ y ≤ comptonY m x c) := by
    intro c hc
    have hY := comptonY_pos hm hx hc
    have e1 : comptonCos m x y - c = m ^ 2 * (1 / comptonY m x c - 1 / y) := by
      simp only [comptonCos, comptonY, one_div, inv_inv]
      field_simp
      ring
    have m2 : (0 : ℝ) < m ^ 2 := pow_pos hm 2
    constructor
    · rw [← sub_nonneg, e1, mul_nonneg_iff_of_pos_left m2, sub_nonneg,
        one_div_le_one_div hy hY]
    · rw [← sub_nonpos, e1, ← neg_nonneg, ← mul_neg, mul_nonneg_iff_of_pos_left m2,
        neg_nonneg, sub_nonpos, one_div_le_one_div hY hy]
  rw [mem_Icc, (key c₁ h1).1, (key c₂ h2).2]

/-- **The centre of momentum frame** of Compton scattering, with `x = p·k`, `s = m² + 2x`, the
momentum `q = x/√s` and the energy `E` of the electron: `E = (s + m²)/(2√s)`, `E + q = √s`, and
`p·k' = q (E - q)` at backward scattering. -/
private theorem compton_frame {m x s q E : ℝ} (hm : 0 < m) (hx : 0 < x) (hsx : s = m ^ 2 + 2 * x)
    (hq : q = x / √s) (hE : E = shellEnergy m q) :
    E = (s + m ^ 2) / (2 * √s) ∧ E + q = √s ∧ q < E ∧ comptonY m x (-1) = q * (E - q) := by
  have hs0 : 0 < s := by
    rw [hsx]
    positivity
  have hrt : 0 < √s := sqrt_pos.2 hs0
  have hsq : (√s) ^ 2 = s := sq_sqrt hs0.le
  have hq0 : 0 < q := hq ▸ div_pos hx hrt
  have hE0 : 0 < E := hE ▸ shellEnergy_pos m hq0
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
  have hEq0 : q < E := by
    have h3 : q ^ 2 < E ^ 2 := by
      rw [hE, shellEnergy_sq]
      exact lt_add_of_pos_right _ (pow_pos hm 2)
    exact (pow_lt_pow_iff_left₀ hq0.le hE0.le two_ne_zero).1 h3
  have hqE : q * (E + q) = x := by
    rw [hEq, hq, div_mul_cancel₀ _ hrt.ne']
  refine ⟨hEval, hEq, hEq0, ?_⟩
  have h3 : (E - q) * (E + q) = m ^ 2 := by
    have : E ^ 2 = q ^ 2 + m ^ 2 := by rw [hE, shellEnergy_sq]
    linear_combination this
  have h4 : 0 < E - q := sub_pos.2 hEq0
  have h5 : 0 < E + q := by positivity
  have h6 : (E - q) + 2 * q = E + q := by ring
  simp only [comptonY]
  refine inv_eq_of_mul_eq_one_left ?_
  rw [← hqE, ← h3]
  have := hq0.ne'
  have := h4.ne'
  have := h5.ne'
  field_simp
  linear_combination h6

/-- **The support of the density**: a final photon of momentum of length `r` at the cosine `z`
with `p·k' = r (E + q z)` in the window has `r` between two positive bounds. -/
private theorem compton_support {m x q E c₁ c₂ r z : ℝ} (hm : 0 < m) (hx : 0 < x) (hq : 0 < q)
    (hqE : q < E) (h1 : -1 ≤ c₁) (h12 : c₁ ≤ c₂) (h2 : c₂ ≤ 1)
    (hr : 0 < r) (hz : z ∈ Icc (-1 : ℝ) 1) (hl : (comptonY m x c₁ / r - E) / q ≤ z)
    (hu : z ≤ (comptonY m x c₂ / r - E) / q) :
    r ∈ Icc (comptonY m x (-1) / (E + q)) (x / (E - q)) ∧
      comptonY m x (-1) ≤ r * (E + q * z) := by
  have hl' : comptonY m x c₁ ≤ r * (E + q * z) := by
    simp only [div_le_iff₀ hq, sub_le_iff_le_add, div_le_iff₀ hr] at hl
    linarith
  have hu' : r * (E + q * z) ≤ comptonY m x c₂ := by
    simp only [le_div_iff₀ hq, le_sub_iff_add_le, le_div_iff₀ hr] at hu
    linarith
  have hyl : comptonY m x (-1) ≤ r * (E + q * z) :=
    (comptonY_mono hm hx h1 (h12.trans h2)).trans hl'
  have hEq : 0 < E + q := by linarith
  refine ⟨⟨?_, ?_⟩, hyl⟩
  · rw [div_le_iff₀ hEq]
    refine hyl.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hr.le)
    exact mul_le_of_le_one_right hq.le hz.2
  · have hYx : comptonY m x 1 = x := by simp [comptonY]
    rw [le_div_iff₀ (sub_pos.2 hqE)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hr.le)
      (hu'.trans ((comptonY_mono hm hx h2 le_rfl).trans_eq hYx))
    have := mul_le_mul_of_nonneg_left hz.1 hq.le
    linarith

/-- **The density of states** of Compton scattering as a function of the length `r` of the
momentum of the final photon and of its cosine `z` with the initial one. -/
private theorem comptonSquareOn_div_eq (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (e : ℝ) {m x q E c₁ c₂ : ℝ} (hm : 0 < m) (hx : 0 < x) (hq : 0 < q) (hE : E = shellEnergy m q)
    (hqE : q < E) (hxq : q * (E + q) = x) (h1 : -1 ≤ c₁) (h12 : c₁ ≤ c₂) (h2 : c₂ ≤ 1)
    {k : Momentum} (hk : ‖k‖ = q) {u : Fin 2 → n → ℂ}
    (hu : IsSpinorPair γ m (fourMomentum m (-k)) u) {u' : Momentum → Fin 2 → n → ℂ}
    (hu' : ∀ q, IsSpinorPair γ m (fourMomentum m q) (u' q)) {p : Momentum} (hp : p ≠ 0) :
    comptonSquareOn m e (Icc c₁ c₂) γ k u u' p (-p)
        / (4 * particleEnergy 0 p * particleEnergy m (-p))
      = if (comptonY m x c₁ / ‖p‖ - E) / q ≤ ⟪q⁻¹ • k, p⟫ / ‖p‖
            ∧ ⟪q⁻¹ • k, p⟫ / ‖p‖ ≤ (comptonY m x c₂ / ‖p‖ - E) / q then
          comptonDensity e m x q E (comptonY m x (-1) / (E + q)) ‖p‖ (⟪q⁻¹ • k, p⟫ / ‖p‖)
        else 0 := by
  set r := ‖p‖ with hr
  set z := ⟪q⁻¹ • k, p⟫ / r with hz
  have hr0 : 0 < r := norm_pos_iff.2 hp
  have hzm : z ∈ Icc (-1 : ℝ) 1 := by
    have h3 := abs_real_inner_le_norm (q⁻¹ • k) p
    rw [norm_smul, hk, norm_inv, Real.norm_of_nonneg hq.le, inv_mul_cancel₀ hq.ne', one_mul,
      ← hr] at h3
    rw [mem_Icc, ← abs_le, hz, abs_div, abs_of_pos hr0, div_le_one hr0]
    exact h3
  have hkp : ⟪k, p⟫ = q * r * z := by
    rw [hz, real_inner_smul_left]
    have := hq.ne'
    have := hr0.ne'
    field_simp
  have haa : minkowski (fourMomentum m (-k)) (fourMomentum m (-k)) = m ^ 2 :=
    minkowski_fourMomentum_self _ _
  have hbb : minkowski (fourMomentum 0 k) (fourMomentum 0 k) = 0 := by
    rw [minkowski_fourMomentum_self, zero_pow two_ne_zero]
  have hEk : particleEnergy m (-k) = E := by rw [particleEnergy, norm_neg, hk, hE]
  have hab : minkowski (fourMomentum m (-k)) (fourMomentum 0 k) = x := by
    rw [minkowski_fourMomentum, hEk, particleEnergy_massless, inner_neg_left,
      real_inner_self_eq_norm_sq, hk, ← hxq]
    ring
  set a := fourMomentum m (-k) with ha
  set b := fourMomentum 0 k with hb
  set c := fourMomentum 0 p with hc
  set d := fourMomentum m (-p) with hd
  have hEp : particleEnergy m (-p) = shellEnergy m r := by
    rw [particleEnergy, norm_neg]
  have hac : minkowski a c = r * (E + q * z) := by
    rw [ha, hc, minkowski_fourMomentum, hEk, particleEnergy_massless, inner_neg_left, hkp, ← hr]
    ring
  have hbc : minkowski b c = q * r * (1 - z) := by
    rw [hb, hc, minkowski_fourMomentum, particleEnergy_massless, particleEnergy_massless, hkp,
      hk, ← hr]
    ring
  have had : minkowski a d = E * shellEnergy m r - q * r * z := by
    rw [ha, hd, minkowski_fourMomentum, hEk, hEp, inner_neg_neg, hkp]
  have hbd : minkowski b d = q * shellEnergy m r + q * r * z := by
    rw [hb, hd, minkowski_fourMomentum, particleEnergy_massless, hEp, inner_neg_right, hkp, hk,
      sub_neg_eq_add]
  have hcd : minkowski c d = r * shellEnergy m r + r ^ 2 := by
    rw [hc, hd, minkowski_fourMomentum, particleEnergy_massless, hEp, inner_neg_right,
      real_inner_self_eq_norm_sq, sub_neg_eq_add, ← hr]
  have hy : 0 < r * (E + q * z) := by
    refine mul_pos hr0 ?_
    have := mul_le_mul_of_nonneg_left hzm.1 hq.le
    linarith
  have hcos : comptonCos m x (r * (E + q * z)) ∈ Icc c₁ c₂ ↔
      (comptonY m x c₁ / r - E) / q ≤ z ∧ z ≤ (comptonY m x c₂ / r - E) / q := by
    rw [comptonCos_mem_Icc_iff hm hx hy (h12.trans h2) h2]
    simp only [div_le_iff₀ hq, le_div_iff₀ hq, sub_le_iff_le_add, le_sub_iff_add_le,
      div_le_iff₀ hr0, le_div_iff₀ hr0]
    constructor <;> intro ⟨u1, u2⟩ <;> constructor <;> linarith
  rw [comptonSquareOn, ← ha, ← hb, ← hc, hab, hac, particleEnergy_massless, hEp, ← hr]
  simp only [← hcos]
  split_ifs with hcS
  · obtain ⟨hz1, hz2⟩ := hcos.1 hcS
    obtain ⟨hrm, hyl⟩ := compton_support hm hx hq hqE h1 h12 h2 hr0 hzm hz1 hz2
    have hcc : minkowski c c = 0 := by
      rw [hc, minkowski_fourMomentum_self, zero_pow two_ne_zero]
    have h3 := spinSum_fourMomentum h hcard (by rfl) hu
    have h4 := spinSum_fourMomentum h hcard (by rfl) (hu' (-p))
    rw [comptonSquare_eq_poly h hcard haa hbb hcc h3 h4, hab, hac, hbc, had, hbd, hcd]
    simp only [comptonDensity, max_eq_left hyl, max_eq_left hrm.1]
  · rw [zero_div]

/-- **The cosines on the energy shell**: a final photon of momentum `q` whose cosine in the rest
frame of the electron is `c ∈ [-1, 1]` has the cosine `(Y c/q - E)/q ∈ [-1, 1]` with the initial
photon in the centre of momentum frame, `Y c = comptonY m x c`. -/
private theorem compton_shellCos_mem {m x q E c : ℝ} (hm : 0 < m) (hx : 0 < x) (hq : 0 < q)
    (hqE : q * (E + q) = x) (hYm : comptonY m x (-1) = q * (E - q)) (hc : c ∈ Icc (-1 : ℝ) 1) :
    (comptonY m x c / q - E) / q ∈ Icc (-1 : ℝ) 1 := by
  have hl : q * (E - q) ≤ comptonY m x c := hYm ▸ comptonY_mono hm hx hc.1 hc.2
  have hu : comptonY m x c ≤ q * (E + q) := by
    rw [hqE]
    exact (comptonY_mono hm hx hc.2 le_rfl).trans_eq (by simp [comptonY])
  rw [mem_Icc, le_div_iff₀ hq, div_le_iff₀ hq, le_sub_iff_add_le, sub_le_iff_le_add,
    le_div_iff₀ hq, div_le_iff₀ hq]
  exact ⟨by linear_combination hl, by linear_combination hu⟩

/-- **The golden rule for Compton scattering** as an integral over the cosines on the energy
shell: the cross section is determined by the density of states at the momentum `q = x/√s`. -/
private theorem isCrossSection_comptonSquareOn_iff (h : IsGammaFamily γ)
    (hcard : Fintype.card n = 4) (e : ℝ) {m x s q E c₁ c₂ σ : ℝ} (hm : 0 < m) (hx : 0 < x)
    (hsx : s = m ^ 2 + 2 * x) (hq : q = x / √s) (hE : E = shellEnergy m q) (h1 : -1 ≤ c₁)
    (h12 : c₁ ≤ c₂) (h2 : c₂ ≤ 1) {k : Momentum} (hk : ‖k‖ = q) {u : Fin 2 → n → ℂ}
    (hu : IsSpinorPair γ m (fourMomentum m (-k)) u) {u' : Momentum → Fin 2 → n → ℂ}
    (hu' : ∀ q, IsSpinorPair γ m (fourMomentum m q) (u' q)) :
    IsCrossSectionCM s m 0 0 m (comptonSquareOn m e (Icc c₁ c₂) γ k u u') σ
      ↔ σ = (4 * √(((s - m ^ 2 - 0 ^ 2) / 2) ^ 2 - m ^ 2 * 0 ^ 2))⁻¹ * ((2 * π) ^ 2)⁻¹
        * (2 * π * (q ^ 2
          * (∫ z in (comptonY m x c₁ / q - E) / q..(comptonY m x c₂ / q - E) / q,
              comptonDensity e m x q E (comptonY m x (-1) / (E + q)) q z)
          * ((s + m ^ 2) / (2 * s)))) := by
  have hs0 : 0 < s := by
    rw [hsx]
    positivity
  have hrt : 0 < √s := sqrt_pos.2 hs0
  have hq0 : 0 < q := hq ▸ div_pos hx hrt
  have hE0 : 0 < E := hE ▸ shellEnergy_pos m hq0
  obtain ⟨-, hEq, hEq0, hYm⟩ := compton_frame hm hx hsx hq hE
  have hqE : q * (E + q) = x := by rw [hEq, hq, div_mul_cancel₀ _ hrt.ne']
  set Y : ℝ → ℝ := comptonY m x with hY
  have hYmono : ∀ a b, a ≤ b → b ≤ 1 → Y a ≤ Y b := fun a b hab hb =>
    comptonY_mono hm hx hab hb
  have hy₀0 : 0 < Y (-1) := comptonY_pos hm hx (by norm_num)
  set w : Momentum := q⁻¹ • k with hw
  have hw1 : ‖w‖ = 1 := by
    rw [hw, norm_smul, hk, norm_inv, Real.norm_of_nonneg hq0.le, inv_mul_cancel₀ hq0.ne']
  -- the density as a function of the radius and of the angle
  set r₀ : ℝ := Y (-1) / (E + q) with hr₀
  set r₁ : ℝ := x / (E - q) with hr₁
  have hr₀0 : 0 < r₀ := div_pos hy₀0 (by positivity)
  set f : ℝ → ℝ → ℝ := comptonDensity e m x q E r₀ with hf
  set z₁ : ℝ → ℝ := fun r => (Y c₁ / r - E) / q with hz₁
  set z₂ : ℝ → ℝ := fun r => (Y c₂ / r - E) / q with hz₂
  set g : ℝ → ℝ → ℝ := fun r z => if z₁ r ≤ z ∧ z ≤ z₂ r then f r z else 0 with hg
  have hfc : Continuous (Function.uncurry f) := continuous_comptonDensity hm hx hr₀0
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
    · have h3 := hC (r, z) ⟨(compton_support hm hx hq0 hEq0 h1 h12 h2 hr hz hc.1 hc.2).1, hz⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)] at h3
      exact h3.trans (le_max_left _ _)
    · rw [abs_zero, mul_zero]
      exact le_max_right _ _
  -- the angular integral on and near the energy shell
  have hz12 : ∀ r, 0 < r → z₁ r ≤ z₂ r := fun r hr =>
    div_le_div_of_nonneg_right (sub_le_sub_right (div_le_div_of_nonneg_right
      (hYmono _ _ h12 h2) hr.le) _) hq0.le
  have hζmem : ∀ c ∈ Icc (-1 : ℝ) 1, (Y c / q - E) / q ∈ Icc (-1 : ℝ) 1 := fun c hc =>
    compton_shellCos_mem hm hx hq0 hqE hYm hc
  have hinner : ∫ z in (-1 : ℝ)..1, g q z = ∫ z in z₁ q..z₂ q, f q z := by
    have h3 := integral_window_eq (f q) (hz12 q hq0)
    rwa [clampUnit_of_mem (show z₁ q ∈ Icc (-1 : ℝ) 1 from hζmem _ ⟨h1, h12.trans h2⟩),
      clampUnit_of_mem (show z₂ q ∈ Icc (-1 : ℝ) 1 from hζmem _ ⟨h1.trans h12, h2⟩)] at h3
  have hG : ContinuousAt (fun r => r ^ 2 * ∫ z in (-1 : ℝ)..1, g r z) q := by
    have hz₁c : ContinuousAt z₁ q :=
      ((continuousAt_const.div continuousAt_id hq0.ne').sub continuousAt_const).div_const _
    have hz₂c : ContinuousAt z₂ q :=
      ((continuousAt_const.div continuousAt_id hq0.ne').sub continuousAt_const).div_const _
    refine (continuousAt_id.pow 2).mul (continuousAt_integral_window hfc hz₁c hz₂c ?_)
    filter_upwards [eventually_gt_nhds hq0] with r hr
    exact hz12 r hr
  have hqs : (s - m ^ 2) / (2 * √s) = q := by
    rw [hq, hsx]
    ring
  have hms : m ^ 2 < s := by linarith
  rw [isCrossSectionCM_massless_massive_angle_iff hms hw1 (g := g) hgm
    (fun _ => ⟨_, fun r z h0 _ hz => hgC r z h0 hz⟩)
    (fun p hp => comptonSquareOn_div_eq h hcard e hm hx hq0 hE hEq0 hqE h1 h12 h2 hk hu hu' hp)
    (by rw [hqs]; exact hG), hqs, hinner]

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
  have hE0 : 0 < E := hE ▸ shellEnergy_pos m hq0
  obtain ⟨hEval, hEq, -, -⟩ := compton_frame hm hx0 hsx hq hE
  have hqE : q * (E + q) = x := by rw [hEq, hq, div_mul_cancel₀ _ hrt.ne']
  have hrq : comptonY m x (-1) / (E + q) ≤ q := by
    rw [div_le_iff₀ (by positivity), hqE]
    exact (comptonY_mono hm hx0 (by norm_num : (-1 : ℝ) ≤ 1) le_rfl).trans_eq (by simp [comptonY])
  rw [isCrossSection_comptonSquareOn_iff h hcard e hm hx0 hsx hq hE h1 h12 h2 hk hu hu',
    comptonDensity_integral hm hω hx h1 h12 h2 hq0 hE hqE hrq]
  refine Eq.congr_right ?_
  have hF : 4 * √(((s - m ^ 2 - 0 ^ 2) / 2) ^ 2 - m ^ 2 * 0 ^ 2) = 4 * x := by
    have h3 : ((s - m ^ 2 - 0 ^ 2) / 2) ^ 2 - m ^ 2 * 0 ^ 2 = x ^ 2 := by
      rw [hsx]
      ring
    rw [h3, sqrt_sq hx0.le]
  have hfac : (s + m ^ 2) / (2 * s) = E / √s := by
    rw [hEval, div_div, mul_assoc, ← sq, hsq]
  have hxs : q * √s = x := by rw [hq, div_mul_cancel₀ _ hrt.ne']
  rw [hF, hfac]
  have := pi_ne_zero
  have := hm.ne'
  have := hE0.ne'
  have := hq0.ne'
  have := hrt.ne'
  rw [← hxs]
  field_simp
  ring

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
