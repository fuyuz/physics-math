module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import PhysicsMath.Mathematics.LegendreGrowth
public import PhysicsMath.ParticlePhysics.ScatteringBounds.PartialWaveSums

/-!
# The bound of Froissart and Martin

Let the absorptive part `∑ (2l+1) Im a_l P_l(z)` converge at one point `z > 1` outside the
physical region, with the value at most `S`. Then, for every `L`,
`σ_tot ≤ (4π/k²) ((L+1)² + S/P_{L+1}(z))`: the waves up to `L` contribute at most as if
`Im a_l = 1`, and the others are small since `P_l(z)` grows with `l`.

At high energy, `k(s)²/s → 1/4`, let the absorptive part converge at
`z₀ = 1 + t₀/(2k²)`, `t₀ > 0` (the momentum transfer `t = t₀`), and be at most `C s^N`, `N ≥ 1`.
Then for every `ε > 0` and all large `s`

`σ_tot ≤ (4π/t₀)((N-1)² + ε) log² s`, `σ_inel ≤ (π/t₀)((N-1)² + ε) log² s`.

With `t₀ = 4m_π²` and `N = 2` the coefficients are `π/m_π²`, between `62` and `63 mb`, and
`π/(4m_π²)`.

## Physical assumptions
**The conservation of probability** for the partial waves. **Analyticity in the momentum
transfer**: the expansion of the absorptive part converges at `t = t₀ > 0` (H. Lehmann and
A. Martin; in axiomatic quantum field theory Martin's domain reaches `t₀ = 4m_π²` for the
scattering of pions). **Polynomial growth** of the absorptive part there, `C s^N` (in axiomatic
field theory `N < 2` for `t < t₀`, Jin and Martin). These two are theorems of axiomatic field
theory which are not proved here; they are hypotheses of the theorems below.
Units `ħ = c = 1`, `s` in the unit in which `log s` is taken.

## Main results
- `totalCrossSection_le`, `inelasticCrossSection_le`: **the bound at one energy**
- `froissart_martin_total`, `froissart_martin_inelastic`
- `froissart_martin_pions`: `N = 2`, `t₀ = 4m²`
- `froissart_coefficient_pions`: `62 mb < π/m_π² < 63 mb`
- `exists_froissart_hypotheses`: the hypotheses can be satisfied

## Not covered
The unit of `s` inside the logarithm, which the bound does not fix; bounds in the average over
the energy.

## References
- M. Froissart, *Asymptotic Behavior and Subtractions in the Mandelstam Representation*, Phys.
  Rev. **123**, 1053 (1961), doi 10.1103/PhysRev.123.1053
- A. Martin, *Unitarity and High-Energy Behavior of Scattering Amplitudes*, Phys. Rev. **129**,
  1432 (1963), doi 10.1103/PhysRev.129.1432
- Y. S. Jin, A. Martin, *Number of Subtractions in Fixed-Transfer Dispersion Relations*, Phys.
  Rev. **135**, B1375 (1964), doi 10.1103/PhysRev.135.B1375
- A. Martin, *Extension of the axiomatic analyticity domain of scattering amplitudes by
  unitarity – I*, Nuovo Cimento A **42**, 930 (1966), doi 10.1007/BF02720568
- L. Łukaszuk, A. Martin, *Absolute upper bounds for ππ scattering*, Nuovo Cimento A **52**, 122
  (1967), doi 10.1007/BF02739279
- A. Martin, *Froissart bound for inelastic cross sections*, Phys. Rev. D **80**, 065013 (2009),
  doi 10.1103/PhysRevD.80.065013
- Particle Data Group, *Review of Particle Physics*: the mass of the charged pion and `(ħc)²`,
  rounded
-/

@[expose] public section

open Complex Finset Filter
open scoped Real Topology

namespace PhysicsMath.ParticlePhysics.ScatteringBounds

open Mathematics ParticlePhysics.WeakBosons

/-! ### The bound at one energy -/

section OneEnergy

variable {a : ℕ → ℂ} {z S : ℝ}

/-- If the absorptive part converges at a point `z ≥ 1`, the waves are unitary waves. -/
theorem isUnitaryWaves_of_summable (ha : ∀ l, IsElasticUnitary (a l)) (hz : 1 ≤ z)
    (hs : Summable fun l : ℕ => (2 * (l : ℝ) + 1) * (a l).im * (legendrePoly l).eval z) :
    IsUnitaryWaves a := by
  refine ⟨ha, .of_nonneg_of_le (fun l => ?_) (fun l => ?_) hs⟩
  · exact mul_nonneg (by positivity) (im_nonneg_of_unitary (ha l))
  · exact le_mul_of_one_le_right (mul_nonneg (by positivity) (im_nonneg_of_unitary (ha l)))
      (one_le_eval_legendrePoly l hz)

/-- The sum of `(2l+1) t_l` is at most `c (L+1)²` from the waves up to `L` and `S/P_{L+1}(z)`
from the others, if `t_l ≤ c` and `t_l ≤ Im a_l`. -/
private theorem tsum_wave_le (ha : ∀ l, IsElasticUnitary (a l)) (hz : 1 ≤ z)
    (hs : Summable fun l : ℕ => (2 * (l : ℝ) + 1) * (a l).im * (legendrePoly l).eval z)
    (hS : ∑' l : ℕ, (2 * (l : ℝ) + 1) * (a l).im * (legendrePoly l).eval z ≤ S)
    {t : ℕ → ℝ} {c : ℝ} (h0 : ∀ l, 0 ≤ t l) (hc : ∀ l, t l ≤ c) (hi : ∀ l, t l ≤ (a l).im)
    (L : ℕ) :
    ∑' l : ℕ, (2 * (l : ℝ) + 1) * t l
      ≤ c * (L + 1) ^ 2 + S / (legendrePoly (L + 1)).eval z := by
  have hP : 0 < (legendrePoly (L + 1)).eval z :=
    zero_lt_one.trans_le (one_le_eval_legendrePoly _ hz)
  have hu := isUnitaryWaves_of_summable ha hz hs
  have ht : Summable fun l : ℕ => (2 * (l : ℝ) + 1) * t l :=
    .of_nonneg_of_le (fun l => mul_nonneg (by positivity) (h0 l))
      (fun l => mul_le_mul_of_nonneg_left (hi l) (by positivity)) hu.summable
  have hpos : ∀ l : ℕ, 0 ≤ (2 * (l : ℝ) + 1) * (a l).im * (legendrePoly l).eval z := fun l =>
    mul_nonneg (mul_nonneg (by positivity) (im_nonneg_of_unitary (ha l)))
      (zero_le_one.trans (one_le_eval_legendrePoly l hz))
  rw [← ht.sum_add_tsum_nat_add (L + 1)]
  refine add_le_add ?_ ?_
  · have e := sum_range_two_mul_add_one (L + 1)
    push_cast at e
    rw [← e, mul_sum]
    refine sum_le_sum fun l _ => ?_
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left (hc l) (by positivity)
  · have hs' := (summable_nat_add_iff (L + 1)).2 hs
    have htail : ∑' l : ℕ, (2 * ((l + (L + 1) : ℕ) : ℝ) + 1) * t (l + (L + 1))
        ≤ (∑' l : ℕ, (2 * ((l + (L + 1) : ℕ) : ℝ) + 1) * (a (l + (L + 1))).im
          * (legendrePoly (l + (L + 1))).eval z) / (legendrePoly (L + 1)).eval z := by
      rw [← tsum_div_const]
      refine ((summable_nat_add_iff (L + 1)).2 ht).tsum_le_tsum (fun l => ?_) (hs'.div_const _)
      rw [le_div_iff₀ hP]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hi _) (by positivity))
        (monotone_eval_legendrePoly hz (Nat.le_add_left _ _)) hP.le
        (mul_nonneg (by positivity) (im_nonneg_of_unitary (ha _)))
    refine htail.trans (div_le_div_of_nonneg_right (le_trans ?_ hS) hP.le)
    rw [← hs.sum_add_tsum_nat_add (L + 1)]
    exact le_add_of_nonneg_left (sum_nonneg fun l _ => hpos l)

/-- **The total cross section at one energy**: `σ_tot ≤ (4π/k²) ((L+1)² + S/P_{L+1}(z))`. -/
theorem totalCrossSection_le (ha : ∀ l, IsElasticUnitary (a l)) (hz : 1 ≤ z)
    (hs : Summable fun l : ℕ => (2 * (l : ℝ) + 1) * (a l).im * (legendrePoly l).eval z)
    (hS : ∑' l : ℕ, (2 * (l : ℝ) + 1) * (a l).im * (legendrePoly l).eval z ≤ S)
    (k : ℝ) (L : ℕ) :
    totalCrossSection k a
      ≤ 4 * π / k ^ 2 * ((L + 1) ^ 2 + S / (legendrePoly (L + 1)).eval z) := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa using tsum_wave_le ha hz hs hS (t := fun l => (a l).im) (c := 1)
    (fun l => im_nonneg_of_unitary (ha l)) (fun l => im_le_one_of_unitary (ha l))
    (fun _ => le_rfl) L

/-- **The inelastic cross section at one energy**:
`σ_inel ≤ (4π/k²) ((L+1)²/4 + S/P_{L+1}(z))`. -/
theorem inelasticCrossSection_le (ha : ∀ l, IsElasticUnitary (a l)) (hz : 1 ≤ z)
    (hs : Summable fun l : ℕ => (2 * (l : ℝ) + 1) * (a l).im * (legendrePoly l).eval z)
    (hS : ∑' l : ℕ, (2 * (l : ℝ) + 1) * (a l).im * (legendrePoly l).eval z ≤ S)
    (k : ℝ) (L : ℕ) :
    inelasticCrossSection k a
      ≤ 4 * π / k ^ 2 * ((L + 1) ^ 2 / 4 + S / (legendrePoly (L + 1)).eval z) := by
  rw [(isUnitaryWaves_of_summable ha hz hs).inelasticCrossSection_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (tsum_wave_le ha hz hs hS (t := fun l => (a l).im - ‖a l‖ ^ 2) (c := 1 / 4)
    (fun l => sub_nonneg.2 (normSq_le_im (ha l))) (fun l => im_sub_normSq_le (a l))
    (fun l => sub_le_self _ (sq_nonneg _)) L).trans_eq ?_
  ring

end OneEnergy

/-! ### High energy -/

/-- The angle with `cosh θ = 1 + t₀/(2k²)`. -/
private noncomputable def transferAngle (t₀ k : ℝ) : ℝ := 2 * Real.arsinh (√t₀ / (2 * |k|))

private theorem cosh_transferAngle {t₀ : ℝ} (ht : 0 ≤ t₀) (k : ℝ) :
    Real.cosh (transferAngle t₀ k) = 1 + t₀ / (2 * k ^ 2) := by
  rw [transferAngle, Real.cosh_two_mul, Real.cosh_sq, Real.sinh_arsinh, div_pow, mul_pow, sq_abs,
    Real.sq_sqrt ht]
  ring

private theorem tendsto_arsinh_div :
    Tendsto (fun x => Real.arsinh x / x) (𝓝[≠] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_arsinh 0).tendsto_slope_zero
  simpa [div_eq_inv_mul] using h

/-- `θ |k| → √t₀`. -/
private theorem tendsto_transferAngle_mul {t₀ : ℝ} (ht : 0 < t₀) {k : ℝ → ℝ}
    (hk : Tendsto (fun s => |k s|) atTop atTop) :
    Tendsto (fun s => transferAngle t₀ (k s) * |k s|) atTop (𝓝 √t₀) := by
  have hx : Tendsto (fun s => √t₀ / (2 * |k s|)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hk.const_mul_atTop two_pos).const_div_atTop _, ?_⟩
    filter_upwards [hk.eventually_gt_atTop 0] with s hs
    exact (div_pos (Real.sqrt_pos.2 ht) (mul_pos two_pos hs)).ne'
  have h := (tendsto_arsinh_div.comp hx).const_mul √t₀
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [hk.eventually_gt_atTop 0] with s hs
  have := (Real.sqrt_pos.2 ht).ne'
  rw [Function.comp_apply, transferAngle]
  field_simp

private theorem tendsto_abs_momentum {k : ℝ → ℝ}
    (hk : Tendsto (fun s => k s ^ 2 / s) atTop (𝓝 (1 / 4))) :
    Tendsto (fun s => |k s|) atTop atTop := by
  have h : Tendsto (fun s => k s ^ 2) atTop atTop := by
    refine (hk.pos_mul_atTop (by norm_num) tendsto_id).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with s hs
    exact div_mul_cancel₀ _ hs
  refine (Real.tendsto_sqrt_atTop.comp h).congr fun s => ?_
  exact Real.sqrt_sq_eq_abs _

/-- The number of waves `L + 1 ≥ lam log s/θ` and a loss `δ` can be chosen such that an
exponent is left over beyond the power `N - 1`. -/
private theorem exists_edge_exponent {N ε : ℝ} (hN : 1 ≤ N) (hε : 0 < ε) :
    ∃ lam δ : ℝ, 0 < lam ∧ lam ^ 2 = (N - 1) ^ 2 + ε / 2 ∧ 0 < δ ∧ δ < 1 ∧
      0 < (1 - δ) * lam - (N - 1) := by
  set lam := √((N - 1) ^ 2 + ε / 2) with hlam
  have hlam2 : lam ^ 2 = (N - 1) ^ 2 + ε / 2 := Real.sq_sqrt (by positivity)
  have hlam0 : 0 < lam := Real.sqrt_pos.2 (by positivity)
  have hlamN : N - 1 < lam := by
    refine lt_of_pow_lt_pow_left₀ 2 hlam0.le ?_
    rw [hlam2]
    linarith
  set δ := (lam - (N - 1)) / (2 * lam) with hδ
  have hδ1 : δ < 1 := by
    rw [hδ, div_lt_one (by positivity)]
    linarith
  have he : (1 - δ) * lam - (N - 1) = (lam - (N - 1)) / 2 := by
    rw [hδ]
    field_simp
    ring
  exact ⟨lam, δ, hlam0, hlam2, div_pos (by linarith) (by positivity), hδ1, by rw [he]; linarith⟩

/-- The growth `P_l(cosh θ) ≥ c e^{(1-δ)lθ}` at the edge `l = ⌊lam log s/θ⌋ + 1` is a power
of `s`. -/
private theorem rpow_le_eval_legendrePoly_edge {c₁ δ θ lam s : ℝ}
    (hgrow : ∀ (l : ℕ) (θ : ℝ), 0 ≤ θ →
      c₁ * Real.exp ((1 - δ) * l * θ) ≤ (legendrePoly l).eval (Real.cosh θ))
    (hc₁ : 0 < c₁) (hδ : δ < 1) (hθ : 0 < θ) (hs : 0 < s) :
    c₁ * s ^ ((1 - δ) * lam)
      ≤ (legendrePoly (⌊lam * Real.log s / θ⌋₊ + 1)).eval (Real.cosh θ) := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hc₁.le) (hgrow _ θ hθ.le)
  rw [Real.rpow_def_of_pos hs, Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hθ).1
    (Nat.lt_floor_add_one (lam * Real.log s / θ))).le (sub_nonneg.2 hδ.le)
  push_cast
  linear_combination h

/-- The bound for a general weight `c` of the waves below the edge. -/
private theorem eventually_le_log_sq {σ k S : ℝ → ℝ} {z : ℝ → ℝ} {t₀ C N c ε : ℝ} (ht : 0 < t₀)
    (hN : 1 ≤ N) (hc : 0 < c) (hε : 0 < ε)
    (hk : Tendsto (fun s => k s ^ 2 / s) atTop (𝓝 (1 / 4)))
    (hz : ∀ s, z s = 1 + t₀ / (2 * k s ^ 2))
    (hS : ∀ᶠ s in atTop, S s ≤ C * s ^ N)
    (hS0 : ∀ᶠ s in atTop, 0 ≤ S s)
    (hσ : ∀ᶠ s in atTop, ∀ L : ℕ,
      σ s ≤ 4 * π / k s ^ 2 * (c * (L + 1) ^ 2 + S s / (legendrePoly (L + 1)).eval (z s))) :
    ∀ᶠ s in atTop, σ s ≤ 4 * π * c / t₀ * ((N - 1) ^ 2 + ε) * Real.log s ^ 2 := by
  obtain ⟨lam, δ, hlam0, hlam2, hδ0, hδ1, he0⟩ := exists_edge_exponent hN hε
  -- the exponent left over
  set e := (1 - δ) * lam - (N - 1) with he
  obtain ⟨c₁, hc₁, hgrow⟩ := exists_exp_le_eval_legendrePoly_cosh hδ0 hδ1
  have hk' := tendsto_abs_momentum hk
  have hθk := tendsto_transferAngle_mul ht hk'
  have hlog := Real.tendsto_log_atTop
  -- the bound divided by `log² s`
  set B : ℝ → ℝ := fun s => 4 * π * (c * (lam / (transferAngle t₀ (k s) * |k s|)
      + (|k s| * Real.log s)⁻¹) ^ 2
      + C / c₁ * s ^ (-e) * (k s ^ 2 / s)⁻¹ * (Real.log s ^ 2)⁻¹) with hB
  have hBlim : Tendsto B atTop (𝓝 (4 * π * (c * (lam / √t₀ + 0) ^ 2
      + C / c₁ * 0 * (1 / 4)⁻¹ * 0))) := by
    refine ((((tendsto_const_nhds.div hθk (Real.sqrt_pos.2 ht).ne').add
      (hk'.atTop_mul_atTop₀ hlog).inv_tendsto_atTop).pow 2).const_mul c |>.add
      ((((tendsto_rpow_neg_atTop he0).const_mul (C / c₁)).mul
        (hk.inv₀ (by norm_num))).mul ?_)).const_mul (4 * π)
    exact ((tendsto_pow_atTop two_ne_zero).comp hlog).inv_tendsto_atTop
  have hlim : 4 * π * (c * (lam / √t₀ + 0) ^ 2 + C / c₁ * 0 * (1 / 4)⁻¹ * 0)
      < 4 * π * c / t₀ * ((N - 1) ^ 2 + ε) := by
    simp only [mul_zero, zero_mul, add_zero]
    rw [div_pow, Real.sq_sqrt ht.le, hlam2]
    have h : 4 * π * c / t₀ * ((N - 1) ^ 2 + ε) - 4 * π * (c * (((N - 1) ^ 2 + ε / 2) / t₀))
        = 4 * π * c / t₀ * (ε / 2) := by ring
    have : 0 < 4 * π * c / t₀ * (ε / 2) := by positivity
    linarith
  filter_upwards [hBlim.eventually_lt_const hlim, hS, hS0, hσ, hk'.eventually_gt_atTop 0,
    eventually_gt_atTop 1] with s hBs hSs hS0s hσs hks hs1
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hlogs : 0 < Real.log s := Real.log_pos hs1
  set θ := transferAngle t₀ (k s) with hθ
  have hθ0 : 0 < θ := by
    rw [hθ, transferAngle]
    exact mul_pos two_pos (Real.arsinh_pos_iff.2
      (div_pos (Real.sqrt_pos.2 ht) (mul_pos two_pos hks)))
  -- the edge
  set L := ⌊lam * Real.log s / θ⌋₊ with hL
  have hLle : (L : ℝ) ≤ lam * Real.log s / θ := Nat.floor_le (by positivity)
  have hP : c₁ * s ^ ((1 - δ) * lam) ≤ (legendrePoly (L + 1)).eval (z s) := by
    rw [hz, ← cosh_transferAngle ht.le, ← hθ, hL]
    exact rpow_le_eval_legendrePoly_edge hgrow hc₁ hδ1 hθ0 hs0
  have hpow : 0 < c₁ * s ^ ((1 - δ) * lam) := mul_pos hc₁ (Real.rpow_pos_of_pos hs0 _)
  have htail : S s / (legendrePoly (L + 1)).eval (z s) ≤ C / c₁ * s ^ (-e) * s := by
    refine (div_le_div₀ (hS0s.trans hSs) hSs hpow hP).trans_eq ?_
    have h : s ^ N = s ^ (-e) * s * s ^ ((1 - δ) * lam) := by
      have h' : s ^ N = s ^ (-e) * s ^ (1 : ℝ) * s ^ ((1 - δ) * lam) := by
        rw [← Real.rpow_add hs0, ← Real.rpow_add hs0, he]
        congr 1
        ring
      rwa [Real.rpow_one] at h'
    have := (Real.rpow_pos_of_pos hs0 ((1 - δ) * lam)).ne'
    rw [h]
    field_simp
  have hLb : ((L : ℝ) + 1) ^ 2 ≤ (lam * Real.log s / θ + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have key : σ s ≤ B s * Real.log s ^ 2 := by
    refine (hσs L).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hLb hc.le) htail)
      (by positivity)).trans_eq ?_
    have hk2 : k s ^ 2 = |k s| ^ 2 := (sq_abs _).symm
    simp only [hB, ← hθ, hk2]
    have := hlogs.ne'
    have := hθ0.ne'
    have := hks.ne'
    have := hs0.ne'
    field_simp
  exact key.trans (mul_le_mul_of_nonneg_right hBs.le (sq_nonneg _))

section HighEnergy

variable {a : ℝ → ℕ → ℂ} {k : ℝ → ℝ} {t₀ C N ε : ℝ}

/-- **The bound of Froissart and Martin**: `σ_tot ≤ (4π/t₀)((N-1)² + ε) log² s` for large `s`. -/
theorem froissart_martin_total (ht : 0 < t₀) (hN : 1 ≤ N) (hε : 0 < ε)
    (hk : Tendsto (fun s => k s ^ 2 / s) atTop (𝓝 (1 / 4)))
    (ha : ∀ᶠ s in atTop, (∀ l, IsElasticUnitary (a s l))
      ∧ Summable (fun l : ℕ => (2 * (l : ℝ) + 1) * (a s l).im
        * (legendrePoly l).eval (1 + t₀ / (2 * k s ^ 2)))
      ∧ ∑' l : ℕ, (2 * (l : ℝ) + 1) * (a s l).im
        * (legendrePoly l).eval (1 + t₀ / (2 * k s ^ 2)) ≤ C * s ^ N) :
    ∀ᶠ s in atTop,
      totalCrossSection (k s) (a s) ≤ 4 * π / t₀ * ((N - 1) ^ 2 + ε) * Real.log s ^ 2 := by
  have hz : ∀ s, (1 : ℝ) ≤ 1 + t₀ / (2 * k s ^ 2) := fun s =>
    le_add_of_nonneg_right (div_nonneg ht.le (by positivity))
  have h := eventually_le_log_sq (σ := fun s => totalCrossSection (k s) (a s)) (c := 1) (C := C)
    (z := fun s => 1 + t₀ / (2 * k s ^ 2))
    (S := fun s => ∑' l : ℕ, (2 * (l : ℝ) + 1) * (a s l).im
      * (legendrePoly l).eval (1 + t₀ / (2 * k s ^ 2))) ht hN one_pos hε hk (fun _ => rfl)
    (ha.mono fun _ h => h.2.2)
    (ha.mono fun s h => tsum_nonneg fun l =>
      mul_nonneg (mul_nonneg (by positivity) (im_nonneg_of_unitary (h.1 l)))
        (zero_le_one.trans (one_le_eval_legendrePoly l (hz s))))
    (ha.mono fun s h L => by
      simpa only [one_mul] using totalCrossSection_le h.1 (hz s) h.2.1 le_rfl (k s) L)
  simpa only [mul_one] using h

/-- **The bound for the inelastic cross section**, four times smaller:
`σ_inel ≤ (π/t₀)((N-1)² + ε) log² s` for large `s`. -/
theorem froissart_martin_inelastic (ht : 0 < t₀) (hN : 1 ≤ N) (hε : 0 < ε)
    (hk : Tendsto (fun s => k s ^ 2 / s) atTop (𝓝 (1 / 4)))
    (ha : ∀ᶠ s in atTop, (∀ l, IsElasticUnitary (a s l))
      ∧ Summable (fun l : ℕ => (2 * (l : ℝ) + 1) * (a s l).im
        * (legendrePoly l).eval (1 + t₀ / (2 * k s ^ 2)))
      ∧ ∑' l : ℕ, (2 * (l : ℝ) + 1) * (a s l).im
        * (legendrePoly l).eval (1 + t₀ / (2 * k s ^ 2)) ≤ C * s ^ N) :
    ∀ᶠ s in atTop,
      inelasticCrossSection (k s) (a s) ≤ π / t₀ * ((N - 1) ^ 2 + ε) * Real.log s ^ 2 := by
  have hz : ∀ s, (1 : ℝ) ≤ 1 + t₀ / (2 * k s ^ 2) := fun s =>
    le_add_of_nonneg_right (div_nonneg ht.le (by positivity))
  have h := eventually_le_log_sq (σ := fun s => inelasticCrossSection (k s) (a s)) (c := 1 / 4)
    (C := C) (z := fun s => 1 + t₀ / (2 * k s ^ 2))
    (S := fun s => ∑' l : ℕ, (2 * (l : ℝ) + 1) * (a s l).im
      * (legendrePoly l).eval (1 + t₀ / (2 * k s ^ 2))) ht hN (by norm_num) hε hk (fun _ => rfl)
    (ha.mono fun _ h => h.2.2)
    (ha.mono fun s h => tsum_nonneg fun l =>
      mul_nonneg (mul_nonneg (by positivity) (im_nonneg_of_unitary (h.1 l)))
        (zero_le_one.trans (one_le_eval_legendrePoly l (hz s))))
    (ha.mono fun s h L => by
      refine (inelasticCrossSection_le h.1 (hz s) h.2.1 le_rfl (k s) L).trans_eq ?_
      ring)
  have e : 4 * π * (1 / 4) / t₀ = π / t₀ := by ring
  simpa only [e] using h

/-- **Pions**: with `t₀ = 4m²` and `N = 2`, `σ_tot ≤ (π/m²)(1 + ε) log² s`. -/
theorem froissart_martin_pions {m : ℝ} (hm : 0 < m) (hε : 0 < ε)
    (hk : Tendsto (fun s => k s ^ 2 / s) atTop (𝓝 (1 / 4)))
    (ha : ∀ᶠ s in atTop, (∀ l, IsElasticUnitary (a s l))
      ∧ Summable (fun l : ℕ => (2 * (l : ℝ) + 1) * (a s l).im
        * (legendrePoly l).eval (1 + 4 * m ^ 2 / (2 * k s ^ 2)))
      ∧ ∑' l : ℕ, (2 * (l : ℝ) + 1) * (a s l).im
        * (legendrePoly l).eval (1 + 4 * m ^ 2 / (2 * k s ^ 2)) ≤ C * s ^ (2 : ℝ)) :
    ∀ᶠ s in atTop,
      totalCrossSection (k s) (a s) ≤ π / m ^ 2 * (1 + ε) * Real.log s ^ 2 := by
  have h := froissart_martin_total (t₀ := 4 * m ^ 2) (N := 2) (by positivity) one_le_two hε hk ha
  have e : 4 * π / (4 * m ^ 2) * ((2 - 1) ^ 2 + ε) = π / m ^ 2 * (1 + ε) := by
    have := hm.ne'
    field_simp
    ring
  simpa only [e] using h

end HighEnergy

/-- `π/m_π²` with `(ħc)² = 0.3893794 GeV² mb` and `m_π = 0.13957 GeV`. -/
theorem froissart_coefficient_pions :
    π * 0.3893794 / 0.13957 ^ 2 ∈ Set.Ioo (62 : ℝ) 63 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    nlinarith
  · rw [div_lt_iff₀ (by norm_num)]
    nlinarith

/-- **The hypotheses can be satisfied**: a constant s-wave, `a_0 = i/2`, and the momentum of two
particles of the mass `m`, `k² = s/4 - m²`. -/
theorem exists_froissart_hypotheses (m t₀ : ℝ) :
    ∃ (a : ℝ → ℕ → ℂ) (k : ℝ → ℝ), Tendsto (fun s => k s ^ 2 / s) atTop (𝓝 (1 / 4))
      ∧ ∀ᶠ s in atTop, (∀ l, IsElasticUnitary (a s l))
        ∧ Summable (fun l : ℕ => (2 * (l : ℝ) + 1) * (a s l).im
          * (legendrePoly l).eval (1 + t₀ / (2 * k s ^ 2)))
        ∧ ∑' l : ℕ, (2 * (l : ℝ) + 1) * (a s l).im
          * (legendrePoly l).eval (1 + t₀ / (2 * k s ^ 2)) ≤ 1 * s ^ (2 : ℝ) := by
  refine ⟨fun _ => Pi.single 0 (I / 2), fun s => √(s / 4 - m ^ 2), ?_, ?_⟩
  · have h : Tendsto (fun s : ℝ => 1 / 4 - m ^ 2 / s) atTop (𝓝 (1 / 4 - 0)) :=
      tendsto_const_nhds.sub (tendsto_id.const_div_atTop _)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (4 * m ^ 2), eventually_gt_atTop 0] with s hs hs0
    rw [Real.sq_sqrt (by linarith)]
    have := hs0.ne'
    field_simp
  · filter_upwards [eventually_ge_atTop 1] with s hs
    set z := 1 + t₀ / (2 * √(s / 4 - m ^ 2) ^ 2)
    have hzero : ∀ l : ℕ, l ≠ 0 → (2 * (l : ℝ) + 1)
        * ((Pi.single 0 (I / 2) : ℕ → ℂ) l).im * (legendrePoly l).eval z = 0 := fun l hl => by
      rw [Pi.single_eq_of_ne hl, zero_im, mul_zero, zero_mul]
    refine ⟨fun l => ?_, (hasSum_single 0 hzero).summable, ?_⟩
    · have h : 1 + 2 * I * (I / 2) = 0 := by linear_combination I_sq
      unfold IsElasticUnitary
      rcases eq_or_ne l 0 with rfl | hl
      · simp [h]
      · simp [hl]
    · rw [tsum_eq_single 0 hzero, Real.rpow_two]
      have h : (1 : ℝ) ≤ s ^ 2 := one_le_pow₀ hs
      rw [Pi.single_eq_same, legendrePoly_zero, Polynomial.eval_one]
      norm_num
      linarith

end PhysicsMath.ParticlePhysics.ScatteringBounds
