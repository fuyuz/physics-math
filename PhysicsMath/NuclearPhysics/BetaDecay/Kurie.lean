module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Order.LeftRightNhds
public import PhysicsMath.NuclearPhysics.BetaDecay.Spectrum

/-!
# The Kurie plot

The **Kurie function** `K(E) = √(rate(E)/(pE))` of the spectrum of the electrons of a beta decay,
with their energy `E` and momentum `p`, is `√((Δ - E)·√((Δ - E)² - m_ν²))`. **It is a straight line
exactly if the neutrino has no mass**, `K = Δ - E`. For `m_ν > 0` the spectrum ends at `Δ - m_ν`,
the curve lies below the line, and its tangent at the end is vertical. So the end of the spectrum
measures the mass of the neutrino.

## Physical assumptions
Those of `BetaDecay/Spectrum.lean`: the rate is proportional to the number of states of the
electron and the neutrino (a constant matrix element), with `E_e + E_ν ≤ Δ`. **The Coulomb factor
is left out**: the field of the nucleus on the electron multiplies the rate by a known function of
the energy, by which the measured rate has to be divided first.

## Main definitions
- `kurie me mν Δ E`

## Main results
- `kurie_massless`: the straight line
- `kurie_lt`: below the line for a massive neutrino
- `exists_kurie_eq_affine_iff`: the plot is a straight line exactly if `m_ν = 0`
- `tendsto_slope_kurie_atBot`: the vertical tangent at the end

## Not covered
The Coulomb function, the recoil of the nucleus, several neutrino masses with mixing, decays into
excited states, and the resolution of a spectrometer.

## References
- F. N. D. Kurie, J. R. Richardson, H. C. Paxton, *The Radiations Emitted from Artificially
  Produced Radioactive Substances. I*, Phys. Rev. **49**, 368 (1936), doi 10.1103/PhysRev.49.368
- E. Fermi, *Versuch einer Theorie der β-Strahlen. I*, Z. Phys. **88**, 161 (1934),
  doi 10.1007/BF01351864
-/

@[expose] public section

open Set Filter Polynomial
open scoped Topology

namespace PhysicsMath.NuclearPhysics

variable {me mν Δ E : ℝ}

/-- The **Kurie function** `√(rate/(pE))`, with the rate `betaSpectrum` and `p = √(E² - me²)`. -/
noncomputable def kurie (me mν Δ E : ℝ) : ℝ :=
  √(betaSpectrum me mν Δ E / (√(E ^ 2 - me ^ 2) * E))

/-- Between the ends of the spectrum the Kurie function is `√((Δ - E)·√((Δ - E)² - mν²))`. -/
theorem kurie_eq (hme : 0 ≤ me) (hE : E ∈ Ioc me (Δ - mν)) :
    kurie me mν Δ E = √((Δ - E) * √((Δ - E) ^ 2 - mν ^ 2)) := by
  have h0 : 0 < E := hme.trans_lt hE.1
  have hp : 0 < √(E ^ 2 - me ^ 2) := by
    refine Real.sqrt_pos.2 (sub_pos.2 ?_)
    exact pow_lt_pow_left₀ hE.1 hme two_ne_zero
  rw [kurie, betaSpectrum, indicator_of_mem (Ioc_subset_Icc_self hE),
    mul_div_cancel_left₀ _ (mul_pos hp h0).ne']

/-- Above the end `Δ - mν` of the spectrum there are no electrons. -/
theorem kurie_eq_zero_of_lt (hE : Δ - mν < E) : kurie me mν Δ E = 0 := by
  rw [kurie, betaSpectrum, indicator_of_notMem
    (show E ∉ Icc me (Δ - mν) from fun h => h.2.not_gt hE), zero_div, Real.sqrt_zero]

/-- **Without a neutrino mass the Kurie plot is the straight line** `Δ - E`. -/
theorem kurie_massless (hme : 0 ≤ me) (hE : E ∈ Ioc me Δ) : kurie me 0 Δ E = Δ - E := by
  have h : 0 ≤ Δ - E := sub_nonneg.2 hE.2
  rw [kurie_eq hme (by rwa [sub_zero]), zero_pow two_ne_zero, sub_zero, Real.sqrt_sq h,
    Real.sqrt_mul_self h]

/-- The spectrum reaches up to `Δ - mν`. -/
theorem kurie_pos (hme : 0 ≤ me) (hmν : 0 ≤ mν) (hE : E ∈ Ioo me (Δ - mν)) :
    0 < kurie me mν Δ E := by
  have h : mν < Δ - E := by linarith [hE.2]
  rw [kurie_eq hme (Ioo_subset_Ioc_self hE)]
  exact Real.sqrt_pos.2 (mul_pos (hmν.trans_lt h)
    (Real.sqrt_pos.2 (sub_pos.2 (pow_lt_pow_left₀ h hmν two_ne_zero))))

/-- **A neutrino mass pushes the plot below the straight line.** -/
theorem kurie_lt (hme : 0 ≤ me) (hmν : 0 < mν) (hE : E ∈ Ioc me (Δ - mν)) :
    kurie me mν Δ E < Δ - E := by
  have h : mν ≤ Δ - E := by linarith [hE.2]
  have h0 : 0 < Δ - E := hmν.trans_le h
  have hs : √((Δ - E) ^ 2 - mν ^ 2) < Δ - E :=
    (Real.sqrt_lt' h0).2 (sub_lt_self _ (pow_pos hmν 2))
  rw [kurie_eq hme hE, Real.sqrt_lt' h0]
  exact (mul_lt_mul_of_pos_left hs h0).trans_eq (sq _).symm

/-- **The Kurie plot is a straight line exactly if the neutrino has no mass.** -/
theorem exists_kurie_eq_affine_iff (hme : 0 ≤ me) (hmν : 0 ≤ mν) (h : me < Δ - mν) :
    (∃ a b : ℝ, ∀ E ∈ Ioo me (Δ - mν), kurie me mν Δ E = a + b * E) ↔ mν = 0 := by
  constructor
  · rintro ⟨a, b, hab⟩
    -- in `x = Δ - E` the fourth power of the line is `x² (x² - mν²)`
    set P : ℝ[X] := (C (a + b * Δ) - C b * X) ^ 4 with hP
    set Q : ℝ[X] := X ^ 4 - C (mν ^ 2) * X ^ 2 with hQ
    have hPQ : P = Q := by
      refine eq_of_infinite_eval_eq P Q ((Ioo_infinite (show mν < Δ - me by linarith)).mono ?_)
      intro x hx
      have hE : Δ - x ∈ Ioo me (Δ - mν) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have h1 := hab _ hE
      rw [kurie_eq hme (Ioo_subset_Ioc_self hE), sub_sub_cancel] at h1
      have hx0 : 0 ≤ x := hmν.trans hx.1.le
      have hxm : 0 ≤ x ^ 2 - mν ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ hmν hx.1.le 2)
      have h2 := congrArg (· ^ 4) h1
      rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (mul_nonneg hx0 (Real.sqrt_nonneg _)),
        mul_pow, Real.sq_sqrt hxm] at h2
      simp only [mem_ofPred_eq, hP, hQ, eval_pow, eval_sub, eval_mul, eval_C, eval_X]
      rw [show a + b * Δ - b * x = a + b * (Δ - x) by ring]
      linear_combination -h2
    -- the constant term vanishes, and then the term with `x²`
    have h0 := congrArg (eval 0) hPQ
    simp only [hP, hQ, eval_pow, eval_sub, eval_mul, eval_C, eval_X, mul_zero, sub_zero,
      zero_pow (four_ne_zero), zero_pow (two_ne_zero)] at h0
    have hc : a + b * Δ = 0 := pow_eq_zero_iff four_ne_zero |>.1 h0
    have h1 := congrArg (eval 1) hPQ
    have h2 := congrArg (eval 2) hPQ
    simp only [hP, hQ, hc, map_zero, zero_sub, eval_pow, eval_sub, eval_neg, eval_mul, eval_C,
      eval_X] at h1 h2
    have : mν ^ 2 = 0 := by linear_combination (16 * h1 - h2) / 12
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  · rintro rfl
    exact ⟨Δ, -1, fun E hE => by
      rw [kurie_massless hme ⟨hE.1, by linarith [hE.2]⟩]
      ring⟩

/-- **The tangent at the end of the spectrum is vertical** for a massive neutrino: the slope of the
chord to the end point tends to `-∞`. -/
theorem tendsto_slope_kurie_atBot (hme : 0 ≤ me) (hmν : 0 < mν) (h : me < Δ - mν) :
    Tendsto (slope (kurie me mν Δ) (Δ - mν)) (𝓝[<] (Δ - mν)) atBot := by
  set e := Δ - mν with he
  have hend : kurie me mν Δ e = 0 := by
    rw [kurie_eq hme ⟨h, le_rfl⟩, he, sub_sub_cancel, sub_self, Real.sqrt_zero, mul_zero,
      Real.sqrt_zero]
  set k := mν * √(2 * mν) with hk
  have hk0 : 0 < k := mul_pos hmν (Real.sqrt_pos.2 (by positivity))
  have hbound : Tendsto (fun E => -√(k / (e - E))) (𝓝[<] e) atBot := by
    refine tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp ?_)
    have h1 : Tendsto (fun E => e - E) (𝓝[<] e) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun E => e - E) (𝓝 e) (𝓝 (e - e)) := tendsto_const_nhds.sub tendsto_id
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun E hE => sub_pos.2 (show E < e from hE)
    exact (h1.inv_tendsto_nhdsGT_zero.const_mul_atTop hk0).congr fun E => by
      rw [Pi.inv_apply, div_eq_mul_inv]
  refine tendsto_atBot_mono' _ ?_ hbound
  filter_upwards [Ioo_mem_nhdsLT (max_lt h (show e - 1 < e by linarith))] with E hE
  obtain ⟨hE1, hE2⟩ := max_lt_iff.1 hE.1
  set d := e - E with hd
  have hd0 : 0 < d := sub_pos.2 hE.2
  have hd1 : d ≤ 1 := by linarith
  have hx : Δ - E = mν + d := by
    rw [hd, he]
    ring
  have hK : √(k * d) ≤ kurie me mν Δ E := by
    rw [kurie_eq hme ⟨hE1, hE.2.le⟩, hx]
    refine Real.sqrt_le_sqrt ?_
    have h1 : √(2 * mν) * √d ≤ √((mν + d) ^ 2 - mν ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h2 : d ≤ √d := Real.le_sqrt_of_sq_le (by nlinarith)
    calc k * d ≤ mν * (√(2 * mν) * √d) := by
          rw [hk, mul_assoc]
          gcongr
      _ ≤ (mν + d) * √((mν + d) ^ 2 - mν ^ 2) := by gcongr; linarith
  have h3 : √(k / d) = √(k * d) / d := by
    rw [eq_div_iff hd0.ne']
    conv_lhs => arg 2; rw [← Real.sqrt_sq hd0.le]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  rw [slope_def_field, hend, sub_zero, show E - e = -d by rw [hd]; ring, div_neg, neg_le_neg_iff,
    h3]
  exact div_le_div_of_nonneg_right hK hd0.le

end PhysicsMath.NuclearPhysics
