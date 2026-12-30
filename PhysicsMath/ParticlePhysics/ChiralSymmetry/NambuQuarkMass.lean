module

public import PhysicsMath.ParticlePhysics.ChiralSymmetry.NambuPion

/-!
# The model of Nambu and Jona-Lasinio with a quark mass

With a quark mass `m₀ > 0` the energy is `(M - m₀)²/(4G) - ν ∫ √(p² + M²)`. For `G > G_c` its
minimum is at a constituent mass larger than the mass of the chiral limit, and the pion is a bound
state of energy `ω > 0` with `ω²` proportional to `m₀` for small `m₀`.

## Physical assumptions
As in `NambuPion.lean` (**mean field**, **cutoff**, random-phase approximation).

## Main definitions
- `njlEnergyMassive ν G Λ m₀ M`, `SolvesMassiveGap`, `constituentMass ν G Λ m₀`

## Main results
- `constituentMass_spec`, `eq_constituentMass`, `isMin_njlEnergyMassive`
- `tendsto_constituentMass`: the chiral limit
- `pion_massive_iff`, `exists_pion_massive`, `tendsto_pion_sq_div`: `ω²` is positive and
  proportional to `m₀` for small `m₀`

## References
- Y. Nambu, G. Jona-Lasinio, *Dynamical Model of Elementary Particles Based on an Analogy with
  Superconductivity. I*, Phys. Rev. 122, 345 (1961)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.ChiralSymmetry

open MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology Real

variable {nu G L M w ω m0 : ℝ}

/-! ### With a quark mass -/

/-- The energy density `(M - m₀)²/(4G) - ν ∫ √(p² + M²)` with the quark mass `m₀`. -/
noncomputable def njlEnergyMassive (nu G L m0 M : ℝ) : ℝ :=
  (M - m0) ^ 2 / (4 * G) - nu * momentumIntegral L fun p => √(p ^ 2 + M ^ 2)

/-- The gap equation with a quark mass, `M (1/(2G) - (ν/2π²) ∫ p²/E) = m₀/(2G)`. -/
def SolvesMassiveGap (nu G L m0 M : ℝ) : Prop :=
  M * (1 / (2 * G) - nu / (2 * π ^ 2) * inverseRootIntegral L (M ^ 2)) = m0 / (2 * G)

private noncomputable def gapFunction (nu G L M : ℝ) : ℝ :=
  M * (1 / (2 * G) - nu / (2 * π ^ 2) * inverseRootIntegral L (M ^ 2))

private theorem continuousOn_gapFunction (hL : 0 ≤ L) :
    ContinuousOn (gapFunction nu G L) (Ici 0) := by
  have h : ContinuousOn (fun M => inverseRootIntegral L (M ^ 2)) (Ici 0) :=
    (continuousOn_inverseRootIntegral hL).comp (continuous_pow 2).continuousOn
      fun M _ => sq_nonneg M
  exact continuousOn_id.mul (continuousOn_const.sub (continuousOn_const.mul h))

/-- Beyond the dynamical mass the gap function is positive and increasing. -/
private theorem gapFunction_facts (hnu : 0 < nu) (hL : 0 < L)
    (hc : criticalCoupling nu L < G) :
    gapFunction nu G L (dynamicalMass nu G L) = 0
      ∧ (∀ M, 0 < M → M ≤ dynamicalMass nu G L → gapFunction nu G L M ≤ 0)
      ∧ StrictMonoOn (gapFunction nu G L) (Ici (dynamicalMass nu G L))
      ∧ ∀ M, dynamicalMass nu G L < M → 0 < gapFunction nu G L M := by
  have hG : 0 < G := (criticalCoupling_pos hnu hL).trans hc
  have hk : 0 < nu / (2 * π ^ 2) := by positivity
  set M0 := dynamicalMass nu G L with hM0
  have hM0pos : 0 < M0 := dynamicalMass_pos hnu hL hc
  have hgap : 1 / (2 * G) = nu / (2 * π ^ 2) * inverseRootIntegral L (M0 ^ 2) :=
    solvesGap_dynamicalMass hnu hL hc
  have hanti := strictAntiOn_inverseRootIntegral hL
  have hle : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      inverseRootIntegral L (b ^ 2) ≤ inverseRootIntegral L (a ^ 2) := fun a b ha hab =>
    hanti.antitoneOn (sq_nonneg a) (sq_nonneg b) (pow_le_pow_left₀ ha hab 2)
  have hbr : ∀ M, M0 ≤ M → 0 ≤ 1 / (2 * G) - nu / (2 * π ^ 2) * inverseRootIntegral L (M ^ 2) :=
    fun M hM => sub_nonneg.2 (hgap ▸ mul_le_mul_of_nonneg_left (hle M0 M hM0pos.le hM) hk.le)
  have h0 : gapFunction nu G L M0 = 0 := by rw [gapFunction, ← hgap, sub_self, mul_zero]
  have hmono : StrictMonoOn (gapFunction nu G L) (Ici M0) := by
    intro a (ha : M0 ≤ a) b (hb : M0 ≤ b) hab
    have ha0 : 0 < a := hM0pos.trans_le ha
    have hlt : inverseRootIntegral L (b ^ 2) < inverseRootIntegral L (a ^ 2) :=
      hanti (sq_nonneg a) (sq_nonneg b) (pow_lt_pow_left₀ hab ha0.le two_ne_zero)
    exact mul_lt_mul' hab.le (sub_lt_sub_left (mul_lt_mul_of_pos_left hlt hk) _) (hbr a ha)
      (ha0.trans hab)
  refine ⟨h0, fun M hM hMM => ?_, hmono, fun M hM => ?_⟩
  · exact mul_nonpos_of_nonneg_of_nonpos hM.le (sub_nonpos.2
      (hgap ▸ mul_le_mul_of_nonneg_left (hle M M0 hM.le hMM) hk.le))
  · exact h0 ▸ hmono self_mem_Ici hM.le hM

/-- **The constituent mass**: the positive solution of the gap equation with a quark mass. -/
noncomputable def constituentMass (nu G L m0 : ℝ) : ℝ :=
  Classical.epsilon fun M => 0 < M ∧ SolvesMassiveGap nu G L m0 M

/-- For `G > G_c` and `m₀ > 0` the constituent mass solves the gap equation and is larger than
the dynamical mass. -/
theorem constituentMass_spec (hnu : 0 < nu) (hL : 0 < L)
    (hc : criticalCoupling nu L < G) (hm : 0 < m0) :
    dynamicalMass nu G L < constituentMass nu G L m0
      ∧ SolvesMassiveGap nu G L m0 (constituentMass nu G L m0) := by
  have hG : 0 < G := (criticalCoupling_pos hnu hL).trans hc
  have hk : 0 < nu / (2 * π ^ 2) := by positivity
  obtain ⟨h0, hneg, hmono, hpos⟩ := gapFunction_facts hnu hL hc
  set M0 := dynamicalMass nu G L with hM0
  have hM0pos : 0 < M0 := dynamicalMass_pos hnu hL hc
  have ht : 0 < m0 / (2 * G) := by positivity
  have hex : ∃ M, 0 < M ∧ SolvesMassiveGap nu G L m0 M := by
    -- for large `M` the integral is small
    have hlim : Tendsto (fun M : ℝ => nu / (2 * π ^ 2) * inverseRootIntegral L (M ^ 2)) atTop
        (𝓝 (nu / (2 * π ^ 2) * 0)) :=
      ((tendsto_inverseRootIntegral hL.le).comp (tendsto_pow_atTop two_ne_zero)).const_mul _
    rw [mul_zero] at hlim
    obtain ⟨X, hX, hXb⟩ := ((hlim.eventually_lt_const (show 0 < 1 / (4 * G) by positivity)).and
      (eventually_ge_atTop (max M0 (2 * m0)))).exists
    have hXM : M0 ≤ X := (le_max_left _ _).trans hXb
    have hX0 : 0 < X := hM0pos.trans_le hXM
    have hbig : m0 / (2 * G) ≤ gapFunction nu G L X := by
      have h1 : m0 / (2 * G) = 2 * m0 * (1 / (4 * G)) := by ring
      have h2 : 1 / (4 * G) ≤ 1 / (2 * G) - nu / (2 * π ^ 2) * inverseRootIntegral L (X ^ 2) := by
        have e : 1 / (2 * G) = 1 / (4 * G) + 1 / (4 * G) := by ring
        linarith
      rw [h1]
      exact mul_le_mul ((le_max_right _ _).trans hXb) h2 (by positivity) hX0.le
    obtain ⟨M, hM, hMt⟩ := intermediate_value_Icc hXM
      ((continuousOn_gapFunction hL.le).mono fun x hx => hM0pos.le.trans hx.1)
      ⟨h0.trans_le ht.le, hbig⟩
    exact ⟨M, hM0pos.trans_le hM.1, hMt⟩
  obtain ⟨hMpos, hM⟩ := Classical.epsilon_spec
    (p := fun M => 0 < M ∧ SolvesMassiveGap nu G L m0 M) hex
  refine ⟨?_, hM⟩
  by_contra hle
  exact ht.not_ge (hM.symm.trans_le (hneg _ hMpos (not_lt.1 hle)))

/-- The positive solution of the massive gap equation is unique. -/
theorem eq_constituentMass (hnu : 0 < nu) (hL : 0 < L)
    (hc : criticalCoupling nu L < G) (hm : 0 < m0) (hM : 0 < M)
    (h : SolvesMassiveGap nu G L m0 M) : M = constituentMass nu G L m0 := by
  have hG : 0 < G := (criticalCoupling_pos hnu hL).trans hc
  obtain ⟨-, hneg, hmono, -⟩ := gapFunction_facts hnu hL hc
  obtain ⟨h1, h2⟩ := constituentMass_spec hnu hL hc hm
  have ht : 0 < m0 / (2 * G) := by positivity
  have hM0 : dynamicalMass nu G L < M := by
    by_contra hle
    exact ht.not_ge (h.symm.trans_le (hneg _ hM (not_lt.1 hle)))
  exact hmono.injOn hM0.le h1.le (h.trans h2.symm)

/-- **The constituent mass is the minimum** of the energy with a quark mass. -/
theorem isMin_njlEnergyMassive (hnu : 0 < nu) (hL : 0 < L)
    (hc : criticalCoupling nu L < G) (hm : 0 < m0) (M : ℝ)
    (hne : M ≠ constituentMass nu G L m0) :
    njlEnergyMassive nu G L m0 (constituentMass nu G L m0) < njlEnergyMassive nu G L m0 M := by
  have hG : 0 < G := (criticalCoupling_pos hnu hL).trans hc
  obtain ⟨h1, h2⟩ := constituentMass_spec hnu hL hc hm
  obtain ⟨-, hneg, hmono, -⟩ := gapFunction_facts hnu hL hc
  set M1 := constituentMass nu G L m0 with hM1
  have hM0pos := dynamicalMass_pos hnu hL hc
  have hM1pos : 0 < M1 := hM0pos.trans h1
  have ht : 0 < m0 / (2 * G) := by positivity
  have hsplit : ∀ x, njlEnergyMassive nu G L m0 x
      = njlEnergy nu G L x + (m0 ^ 2 - 2 * x * m0) / (4 * G) := by
    intro x
    rw [njlEnergyMassive, njlEnergy]
    ring
  have hd : ∀ x, 0 < x → HasDerivAt (njlEnergyMassive nu G L m0)
      (gapFunction nu G L x - m0 / (2 * G)) x := by
    intro x hx
    have h := (hasDerivAt_njlEnergy hL.le nu G hx.ne').add
      (((((hasDerivAt_id x).const_mul 2).mul_const m0).const_sub (m0 ^ 2)).div_const (4 * G))
    rw [show njlEnergyMassive nu G L m0
      = fun x => njlEnergy nu G L x + (m0 ^ 2 - 2 * x * m0) / (4 * G) from funext hsplit]
    refine h.congr_deriv ?_
    rw [gapFunction]
    ring
  have hcont : Continuous (njlEnergyMassive nu G L m0) := by
    have h : njlEnergyMassive nu G L m0 = fun x => (x - m0) ^ 2 / (4 * G)
        - nu / (2 * π ^ 2) * rootIntegral L (x ^ 2) := by
      funext x
      rw [njlEnergyMassive, momentumIntegral_eq hL.le, rootIntegral]
      ring
    have := continuous_rootIntegral L
    rw [h]
    fun_prop
  -- the minimum among `x ≥ 0`
  have hpos : ∀ x, 0 ≤ x → x ≠ M1 →
      njlEnergyMassive nu G L m0 M1 < njlEnergyMassive nu G L m0 x := by
    intro x hx hxne
    rcases hxne.lt_or_gt with hlt | hgt
    · have hanti : StrictAntiOn (njlEnergyMassive nu G L m0) (Icc 0 M1) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc 0 M1) hcont.continuousOn fun y hy => ?_
        rw [interior_Icc] at hy
        rw [(hd y hy.1).deriv, sub_neg]
        rcases le_or_gt y (dynamicalMass nu G L) with hy0 | hy0
        · exact (hneg y hy.1 hy0).trans_lt ht
        · exact (hmono hy0.le h1.le hy.2).trans_eq h2
      exact hanti ⟨hx, hlt.le⟩ (right_mem_Icc.2 hM1pos.le) hlt
    · have hm' : StrictMonoOn (njlEnergyMassive nu G L m0) (Ici M1) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici M1) hcont.continuousOn fun y hy => ?_
        rw [interior_Ici, mem_Ioi] at hy
        rw [(hd y (hM1pos.trans hy)).deriv, sub_pos]
        exact h2.symm.trans_lt (hmono h1.le (h1.trans hy).le hy)
      exact hm' self_mem_Ici hgt.le hgt
  rcases le_or_gt 0 M with hM | hM
  · exact hpos M hM hne
  -- a negative mass costs more than the positive one
  have hflip : njlEnergyMassive nu G L m0 (-M) < njlEnergyMassive nu G L m0 M := by
    have h : njlEnergyMassive nu G L m0 M - njlEnergyMassive nu G L m0 (-M)
        = -M * m0 / G := by
      simp only [njlEnergyMassive, neg_sq]
      ring
    have : 0 < -M * m0 / G := div_pos (mul_pos (neg_pos.2 hM) hm) hG
    linarith
  rcases eq_or_ne (-M) M1 with e | e
  · rwa [← e]
  · exact (hpos (-M) (neg_nonneg.2 hM.le) e).trans hflip

/-- **The chiral limit**: `M(m₀)` tends to the dynamical mass for `m₀ → 0`. -/
theorem tendsto_constituentMass (hnu : 0 < nu) (hL : 0 < L)
    (hc : criticalCoupling nu L < G) :
    Tendsto (constituentMass nu G L) (𝓝[>] 0) (𝓝 (dynamicalMass nu G L)) := by
  have hG : 0 < G := (criticalCoupling_pos hnu hL).trans hc
  obtain ⟨-, -, hmono, hpos⟩ := gapFunction_facts hnu hL hc
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with m0 (hm : 0 < m0)
    exact ha.trans (constituentMass_spec hnu hL hc hm).1
  · have hb' := hpos b hb
    have ht : ∀ᶠ m0 in 𝓝[>] (0 : ℝ), m0 < 2 * G * gapFunction nu G L b :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [ht, self_mem_nhdsWithin] with m0 h1 (hm : 0 < m0)
    obtain ⟨hgt, hsol⟩ := constituentMass_spec hnu hL hc hm
    by_contra hle
    have h2 := hmono.monotoneOn hb.le hgt.le (not_lt.1 hle)
    refine h2.not_gt (hsol.trans_lt ?_)
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * G), mul_comm]
    exact h1

/-- **The equation of the massive pion**: at the constituent mass, a bound state with `ω² < 4M²`
solves `ω² · 2G (ν/2π²) ∫ p²/(E (4E² - ω²)) = m₀/M`. In particular `ω² > 0`. -/
theorem pion_massive_iff (hnu : 0 < nu) (hL : 0 < L)
    (hc : criticalCoupling nu L < G) (hm : 0 < m0)
    (hω : ω ^ 2 < 4 * constituentMass nu G L m0 ^ 2) :
    2 * G * pseudoscalarLoop nu L (constituentMass nu G L m0) ω = 1
      ↔ ω ^ 2 * (2 * G * (nu / (2 * π ^ 2)) * ∫ p in (0 : ℝ)..L,
          p ^ 2 / (√(p ^ 2 + constituentMass nu G L m0 ^ 2)
            * (4 * (p ^ 2 + constituentMass nu G L m0 ^ 2) - ω ^ 2)))
        = m0 / constituentMass nu G L m0 := by
  have hG : 0 < G := (criticalCoupling_pos hnu hL).trans hc
  obtain ⟨h1, h2⟩ := constituentMass_spec hnu hL hc hm
  set M := constituentMass nu G L m0 with hM
  have hMpos : 0 < M := (dynamicalMass_pos hnu hL hc).trans h1
  have h3 : 2 * G * (nu / (2 * π ^ 2) * inverseRootIntegral L (M ^ 2)) = 1 - m0 / M := by
    have h := h2
    unfold SolvesMassiveGap at h
    field_simp at h ⊢
    linear_combination -h
  have h4 : 2 * G * pseudoscalarLoop nu L M ω
      = 1 - m0 / M + ω ^ 2 * (2 * G * (nu / (2 * π ^ 2)) * boundStateIntegral L M (ω ^ 2)) := by
    rw [pseudoscalarLoop_eq hL.le hMpos hω]
    linear_combination h3
  rw [h4, ← boundStateIntegral]
  constructor <;> intro h <;> linear_combination h

/-- The integral of the pion equation at `ω = 0` is, up to a factor of `8`, not smaller for a mass
below twice the given one. -/
private theorem boundStateIntegral_div_eight_le {M0 M : ℝ} (hL : 0 < L) (hM0pos : 0 < M0)
    (hMpos : 0 < M) (hlt : M < 2 * M0) :
    boundStateIntegral L M0 0 / 8 ≤ boundStateIntegral L M 0 := by
  have h0M0 : (0 : ℝ) < 4 * M0 ^ 2 := by positivity
  have h0M : (0 : ℝ) < 4 * M ^ 2 := by positivity
  have h := intervalIntegral.integral_mono_on hL.le
    (((continuous_boundStateIntegrand hM0pos h0M0).intervalIntegrable 0 L).div_const 8)
    ((continuous_boundStateIntegrand hMpos h0M).intervalIntegrable (μ := volume) 0 L)
    fun p _ => ?_
  · rw [intervalIntegral.integral_div] at h
    exact h
  have hE : √(p ^ 2 + M ^ 2) ≤ 2 * √(p ^ 2 + M0 ^ 2) := by
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg p, pow_le_pow_left₀ hMpos.le hlt.le 2]
  have hD : 4 * (p ^ 2 + M ^ 2) - 0 ≤ 4 * (4 * (p ^ 2 + M0 ^ 2) - 0) := by
    nlinarith [sq_nonneg p, pow_le_pow_left₀ hMpos.le hlt.le 2]
  have h8 : √(p ^ 2 + M ^ 2) * (4 * (p ^ 2 + M ^ 2) - 0)
      ≤ 8 * (√(p ^ 2 + M0 ^ 2) * (4 * (p ^ 2 + M0 ^ 2) - 0)) := by
    refine (mul_le_mul hE hD (by nlinarith [sq_nonneg p])
      (by positivity)).trans_eq ?_
    ring
  rw [div_div, mul_comm _ (8 : ℝ)]
  exact div_le_div_of_nonneg_left (sq_nonneg p) (boundStateDenom_pos hMpos h0M p) h8

/-- The integral of the pion equation is continuous in `ω²` below the threshold. -/
private theorem continuousOn_boundStateIntegral {M w0 : ℝ} (L : ℝ) (hMpos : 0 < M)
    (hw0M : w0 < 4 * M ^ 2) : ContinuousOn (boundStateIntegral L M) (Icc 0 w0) := by
  have h' : Continuous fun w => ∫ p in (0 : ℝ)..L,
      p ^ 2 / (√(p ^ 2 + M ^ 2) * (4 * (p ^ 2 + M ^ 2) - min w w0)) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 L
    change Continuous fun q : ℝ × ℝ =>
      q.2 ^ 2 / (√(q.2 ^ 2 + M ^ 2) * (4 * (q.2 ^ 2 + M ^ 2) - min q.1 w0))
    exact (by fun_prop : Continuous fun q : ℝ × ℝ => q.2 ^ 2).div (by fun_prop)
      fun q => (boundStateDenom_pos hMpos ((min_le_right _ _).trans_lt hw0M) q.2).ne'
  refine h'.continuousOn.congr fun w hw => ?_
  beta_reduce
  rw [boundStateIntegral, min_eq_left hw.2]

/-- **For a small quark mass there is a light pion**: a solution `0 < ω < 2M`. -/
theorem exists_pion_massive (hnu : 0 < nu) (hL : 0 < L)
    (hc : criticalCoupling nu L < G) :
    ∀ᶠ m0 in 𝓝[>] (0 : ℝ), ∃ ω, 0 < ω ∧ ω < 2 * constituentMass nu G L m0
      ∧ 2 * G * pseudoscalarLoop nu L (constituentMass nu G L m0) ω = 1 := by
  have hG : 0 < G := (criticalCoupling_pos hnu hL).trans hc
  set M0 := dynamicalMass nu G L with hM0
  have hM0pos : 0 < M0 := dynamicalMass_pos hnu hL hc
  have hk : 0 < nu / (2 * π ^ 2) := by positivity
  set w0 := M0 ^ 2 with hw0
  have hw0pos : 0 < w0 := pow_pos hM0pos 2
  set c := w0 * (2 * G * (nu / (2 * π ^ 2)) * boundStateIntegral L M0 0) with hcdef
  have hcpos : 0 < c := by
    have := boundStateIntegral_pos hL hM0pos (w := 0) (by positivity)
    positivity
  have hlim : Tendsto (fun m0 => m0 / constituentMass nu G L m0) (𝓝[>] 0) (𝓝 (0 / M0)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).div (tendsto_constituentMass hnu hL hc)
      hM0pos.ne'
  rw [zero_div] at hlim
  -- a lower bound of the integral that does not depend on the mass
  have hlow : ∀ᶠ m0 in 𝓝[>] (0 : ℝ),
      boundStateIntegral L M0 0 / 8 ≤ boundStateIntegral L (constituentMass nu G L m0) 0 := by
    have h2 : ∀ᶠ m0 in 𝓝[>] (0 : ℝ), constituentMass nu G L m0 < 2 * M0 :=
      (tendsto_constituentMass hnu hL hc).eventually_lt_const (by linarith)
    filter_upwards [h2, self_mem_nhdsWithin] with m0 hlt (hm : 0 < m0)
    have hgt := (constituentMass_spec hnu hL hc hm).1
    rw [← hM0] at hgt
    set M := constituentMass nu G L m0
    have hMpos : 0 < M := hM0pos.trans hgt
    exact boundStateIntegral_div_eight_le hL hM0pos hMpos hlt
  filter_upwards [hlow, hlim.eventually_lt_const (show 0 < c / 8 by positivity),
    self_mem_nhdsWithin] with m0 hlow hsmall (hm : 0 < m0)
  obtain ⟨hgt, -⟩ := constituentMass_spec hnu hL hc hm
  rw [← hM0] at hgt
  have hiff := fun ω => pion_massive_iff (ω := ω) hnu hL hc hm
  set M := constituentMass nu G L m0
  have hMpos : 0 < M := hM0pos.trans hgt
  have hw0M : w0 < 4 * M ^ 2 := by
    have := pow_lt_pow_left₀ hgt hM0pos.le two_ne_zero
    nlinarith
  set F : ℝ → ℝ := fun w => w * (2 * G * (nu / (2 * π ^ 2)) * boundStateIntegral L M w) with hF
  have hFcont : ContinuousOn F (Icc 0 w0) := by
    exact continuousOn_id.mul
      (continuousOn_const.mul (continuousOn_boundStateIntegral L hMpos hw0M))
  have hF0 : F 0 = 0 := zero_mul _
  have hFw0 : m0 / M < F w0 := by
    have h1 : boundStateIntegral L M0 0 / 8 ≤ boundStateIntegral L M w0 :=
      hlow.trans (boundStateIntegral_mono hL.le hMpos hw0pos.le hw0M)
    refine hsmall.trans_le ?_
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1
      (show 0 ≤ 2 * G * (nu / (2 * π ^ 2)) by positivity)) hw0pos.le
    refine le_of_eq_of_le ?_ h2
    rw [hcdef]
    ring
  have ht : 0 < m0 / M := div_pos hm hMpos
  obtain ⟨w, hw, hFw⟩ := intermediate_value_Icc hw0pos.le hFcont
    ⟨hF0.trans_le ht.le, hFw0.le⟩
  have hwpos : 0 < w := hw.1.lt_of_ne fun e => ht.ne (by rw [← hF0, e, hFw])
  have hw4 : w < 4 * M ^ 2 := hw.2.trans_lt hw0M
  have hsq : √w ^ 2 = w := Real.sq_sqrt hwpos.le
  refine ⟨√w, Real.sqrt_pos.2 hwpos, ?_, ?_⟩
  · refine (Real.sqrt_lt' (by positivity)).2 ?_
    linear_combination hw4
  · refine (hiff (√w) (by rwa [hsq])).2 ?_
    rw [hsq]
    exact hFw

/-- The integral of the pion equation is continuous at the dynamical mass and `ω = 0`. -/
private theorem continuousAt_boundStateIntegral (L : ℝ) (hM : 0 < M) :
    ContinuousAt (fun q : ℝ × ℝ => boundStateIntegral L q.1 q.2) (M, 0) := by
  have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 (M, 0), M / 2 < q.1 ∧ q.2 < (M / 2) ^ 2 :=
    ((continuous_fst.tendsto (M, (0 : ℝ))).eventually_const_lt (half_lt_self hM)).and
      ((continuous_snd.tendsto (M, (0 : ℝ))).eventually_lt_const (pow_pos (half_pos hM) 2))
  have hden : ∀ q : ℝ × ℝ, M / 2 < q.1 → q.2 < (M / 2) ^ 2 → ∀ p : ℝ,
      M / 2 * (3 * (M / 2) ^ 2) ≤ √(p ^ 2 + q.1 ^ 2) * (4 * (p ^ 2 + q.1 ^ 2) - q.2) := by
    intro q h1 h2 p
    have hq : (M / 2) ^ 2 ≤ q.1 ^ 2 := pow_le_pow_left₀ (half_pos hM).le h1.le 2
    refine mul_le_mul ?_ (by nlinarith [sq_nonneg p]) (by positivity) (Real.sqrt_nonneg _)
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg p])
  have hlow : 0 < M / 2 * (3 * (M / 2) ^ 2) := by positivity
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun p => p ^ 2 / (M / 2 * (3 * (M / 2) ^ 2))) ?_ ?_
    ((continuous_pow 2).div_const _ |>.intervalIntegrable 0 L) ?_
  · exact Eventually.of_forall fun q => (by fun_prop : Measurable fun p : ℝ =>
      p ^ 2 / (√(p ^ 2 + q.1 ^ 2) * (4 * (p ^ 2 + q.1 ^ 2) - q.2))).aestronglyMeasurable
  · filter_upwards [hnear] with q hq
    refine ae_of_all _ fun p _ => ?_
    have h := hden q hq.1 hq.2 p
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hlow.le.trans h))]
    exact div_le_div_of_nonneg_left (sq_nonneg p) hlow h
  · refine ae_of_all _ fun p _ => ?_
    refine continuousAt_const.div (by fun_prop) ?_
    exact (hlow.trans_le (hden (M, 0) (half_lt_self hM) (pow_pos (half_pos hM) 2) p)).ne'

/-- **The square of the mass of the pion is proportional to the quark mass**: for any solutions
`ω(m₀)` of the pion equation below `2M`, `ω²/m₀` has a positive finite limit. -/
theorem tendsto_pion_sq_div (hnu : 0 < nu) (hL : 0 < L)
    (hc : criticalCoupling nu L < G) {ω : ℝ → ℝ}
    (hω : ∀ᶠ m0 in 𝓝[>] (0 : ℝ), ω m0 ^ 2 < 4 * constituentMass nu G L m0 ^ 2
      ∧ 2 * G * pseudoscalarLoop nu L (constituentMass nu G L m0) (ω m0) = 1) :
    ∃ A, 0 < A ∧ Tendsto (fun m0 => ω m0 ^ 2 / m0) (𝓝[>] 0) (𝓝 A) := by
  have hG : 0 < G := (criticalCoupling_pos hnu hL).trans hc
  set M0 := dynamicalMass nu G L with hM0
  have hM0pos : 0 < M0 := dynamicalMass_pos hnu hL hc
  have hk : 0 < 2 * G * (nu / (2 * π ^ 2)) := by positivity
  have h00 : (0 : ℝ) < 4 * M0 ^ 2 := by positivity
  have hK0 : 0 < boundStateIntegral L M0 0 := boundStateIntegral_pos hL hM0pos h00
  have hMt := tendsto_constituentMass hnu hL hc
  have hK : ∀ v : ℝ → ℝ, Tendsto v (𝓝[>] 0) (𝓝 0) → Tendsto
      (fun m0 => boundStateIntegral L (constituentMass nu G L m0) (v m0)) (𝓝[>] 0)
      (𝓝 (boundStateIntegral L M0 0)) := fun v hv =>
    Tendsto.comp (g := fun q : ℝ × ℝ => boundStateIntegral L q.1 q.2)
      (f := fun m0 => (constituentMass nu G L m0, v m0))
      (continuousAt_boundStateIntegral L hM0pos).tendsto (hMt.prodMk_nhds hv)
  -- the equation, and `ω → 0`
  have heq : ∀ᶠ m0 in 𝓝[>] (0 : ℝ), ω m0 ^ 2 * (2 * G * (nu / (2 * π ^ 2))
      * boundStateIntegral L (constituentMass nu G L m0) (ω m0 ^ 2))
      = m0 / constituentMass nu G L m0 := by
    filter_upwards [hω, self_mem_nhdsWithin] with m0 h (hm : 0 < m0)
    exact (pion_massive_iff hnu hL hc hm h.1).1 h.2
  have hsq : Tendsto (fun m0 => ω m0 ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun m0 => m0 / constituentMass nu G L m0
        / (2 * G * (nu / (2 * π ^ 2)) * boundStateIntegral L (constituentMass nu G L m0) 0))
        (𝓝[>] 0) (𝓝 (0 / M0 / (2 * G * (nu / (2 * π ^ 2)) * boundStateIntegral L M0 0))) :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).div hMt hM0pos.ne').div
        ((hK (fun _ => 0) tendsto_const_nhds).const_mul _) (mul_pos hk hK0).ne'
    rw [zero_div, zero_div] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [hω, heq, self_mem_nhdsWithin] with m0 h he (hm : 0 < m0)
    have hMpos : 0 < constituentMass nu G L m0 :=
      hM0pos.trans (constituentMass_spec hnu hL hc hm).1
    have hpos := boundStateIntegral_pos hL hMpos (w := 0) (by positivity)
    rw [le_div_iff₀ (mul_pos hk hpos), ← he]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (boundStateIntegral_mono hL.le hMpos (sq_nonneg _) h.1) hk.le) (sq_nonneg _)
  refine ⟨1 / (M0 * (2 * G * (nu / (2 * π ^ 2)) * boundStateIntegral L M0 0)),
    one_div_pos.2 (mul_pos hM0pos (mul_pos hk hK0)), ?_⟩
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).div
    (hMt.mul ((hK _ hsq).const_mul (2 * G * (nu / (2 * π ^ 2)))))
    (mul_pos hM0pos (mul_pos hk hK0)).ne'
  refine hlim.congr' ?_
  filter_upwards [hω, heq, self_mem_nhdsWithin] with m0 h he (hm : 0 < m0)
  have hMpos : 0 < constituentMass nu G L m0 :=
    hM0pos.trans (constituentMass_spec hnu hL hc hm).1
  have hpos := boundStateIntegral_pos hL hMpos h.1
  rw [eq_div_iff hMpos.ne'] at he
  simp only [Pi.div_apply]
  rw [div_eq_div_iff (mul_pos hMpos (mul_pos hk hpos)).ne' hm.ne', one_mul]
  linear_combination -he

end PhysicsMath.ParticlePhysics.ChiralSymmetry
