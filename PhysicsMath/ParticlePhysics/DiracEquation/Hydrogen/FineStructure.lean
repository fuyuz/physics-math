module

public import PhysicsMath.ParticlePhysics.DiracEquation.Hydrogen.BoundStates
public import PhysicsMath.QuantumMechanics.Hydrogen.ExcitedStates

/-!
# The fine structure of the hydrogen atom

For `ζ = Z α → 0` Sommerfeld's formula gives

`E(n, J) = M - M ζ²/(2n²) - (M ζ⁴/(2n⁴)) (n/J - 3/4) + o(ζ⁴)`.

The first term is the rest energy, the second is Bohr's level of the nonrelativistic atom
(`HydrogenAtom.energyLevel`), which is also the limit `c → ∞`, and the third splits the level `n`
according to `J = j + 1/2`. The energy depends on `n` and `J` only, so that `2s_{1/2}` and
`2p_{1/2}` (`κ = ∓1`, `n = 2`) have the same energy: the small difference that Lamb and
Retherford measured is not contained in this theory.

## Physical assumptions
Those of `BoundStates.lean`.

## Conventions
`ħ = c = 1`, except in `tendsto_diracAtomEnergy_nonrelativistic`.

## Main results
- `tendsto_diracAtomEnergy_fineStructure`: the expansion up to `ζ⁴`
- `tendsto_diracAtomEnergy_bohr`: Bohr's levels
- `tendsto_diracAtomEnergy_nonrelativistic`: the limit `c → ∞` is Schrödinger's level
- `tendsto_diracAtomEnergy_splitting`: the splitting of two values of `J`
- `diracAtomEnergy_two_splitting_bounds`: `M ζ⁴/32 ≤ E(2,2) - E(2,1) ≤ M ζ⁴/(32 (1 - ζ²)²)`

## References
- A. Sommerfeld, *Zur Quantentheorie der Spektrallinien*, Ann. Phys. 356, 1 (1916)
- W. Gordon, *Die Energieniveaus des Wasserstoffatoms nach der Diracschen Quantentheorie des
  Elektrons*, Z. Phys. 48, 11 (1928)
- W. E. Lamb, R. C. Retherford, *Fine Structure of the Hydrogen Atom by a Microwave Method*,
  Phys. Rev. 72, 241 (1947)
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace PhysicsMath.ParticlePhysics.DiracEquation

open PhysicsMath.QuantumMechanics.Hydrogen (HydrogenAtom)

variable {M ζ : ℝ} {n J : ℕ}

/-- **The fine structure**: `E(n, J) = M - M ζ²/(2n²) - (M ζ⁴/(2n⁴)) (n/J - 3/4) + o(ζ⁴)`. -/
theorem tendsto_diracAtomEnergy_fineStructure (M : ℝ) (hJ : 1 ≤ J) (hJn : J ≤ n) :
    Tendsto (fun ζ => (diracAtomEnergy M ζ n J - M + M * ζ ^ 2 / (2 * n ^ 2)) / ζ ^ 4)
      (𝓝[≠] 0) (𝓝 (-(M / (2 * n ^ 4) * (n / J - 3 / 4)))) := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hn0 : (0 : ℝ) < n := hJ0.trans_le (by exact_mod_cast hJn)
  set S : ℝ → ℝ := fun ζ => √((J : ℝ) ^ 2 - ζ ^ 2) with hS
  set ν : ℝ → ℝ := fun ζ => n - J + S ζ with hν
  set q : ℝ → ℝ := fun ζ => √(1 + ζ ^ 2 / ν ζ ^ 2) with hq
  set g : ℝ → ℝ := fun ζ => M * ((q ζ + 2) / (2 * q ζ * (q ζ + 1) ^ 2 * ν ζ ^ 4)
    - (n + ν ζ) / (2 * (J + S ζ) * ν ζ ^ 2 * n ^ 2)) with hg
  have hS0 : S 0 = J := by
    simp only [hS, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hJ0.le]
  have hν0 : ν 0 = n := by
    simp only [hν, hS0, sub_add_cancel]
  have hq0 : q 0 = 1 := by
    simp only [hq, zero_pow two_ne_zero, zero_div, add_zero, Real.sqrt_one]
  have hSc : Continuous S := by fun_prop
  have hνc : Continuous ν := by fun_prop
  have hqc : ContinuousAt q 0 :=
    (continuousAt_const.add ((continuousAt_id.pow 2).div (hνc.continuousAt.pow 2)
      (by simp only [Pi.pow_apply, hν0]; exact pow_ne_zero 2 hn0.ne'))).sqrt
  have hgc : ContinuousAt g 0 := by
    refine continuousAt_const.mul (ContinuousAt.sub ?_ ?_)
    · refine (hqc.add continuousAt_const).div ((((continuousAt_const.mul hqc).mul
        ((hqc.add continuousAt_const).pow 2))).mul (hνc.continuousAt.pow 4)) ?_
      rw [hq0, hν0]
      positivity
    · refine (continuousAt_const.add hνc.continuousAt).div
        (((continuousAt_const.mul (continuousAt_const.add hSc.continuousAt)).mul
          (hνc.continuousAt.pow 2)).mul continuousAt_const) ?_
      rw [hS0, hν0]
      positivity
  have hg0 : g 0 = -(M / (2 * n ^ 4) * (n / J - 3 / 4)) := by
    simp only [hg, hq0, hν0, hS0]
    field_simp
    ring
  rw [← hg0]
  refine (hgc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  have hev : ∀ᶠ ζ in 𝓝 (0 : ℝ), ζ ^ 2 < (J : ℝ) ^ 2 ∧ 0 < ν ζ := by
    have h1 : ContinuousAt (fun ζ : ℝ => ζ ^ 2) 0 := continuousAt_id.pow 2
    refine (h1.eventually_lt_const ?_).and (hνc.continuousAt.eventually_const_lt ?_)
    · simpa using pow_pos hJ0 2
    · rwa [hν0]
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with ζ ⟨h1, h2⟩ (h3 : ζ ≠ 0)
  have hSS : S ζ ^ 2 = (J : ℝ) ^ 2 - ζ ^ 2 := Real.sq_sqrt (sub_nonneg.2 h1.le)
  have hS1 : 0 ≤ S ζ := Real.sqrt_nonneg _
  have hqq : q ζ ^ 2 = 1 + ζ ^ 2 / ν ζ ^ 2 := Real.sq_sqrt (by positivity)
  have hq1 : 0 < q ζ := Real.sqrt_pos.2 (by positivity)
  have hE : diracAtomEnergy M ζ n J = M / q ζ := rfl
  have hJS : (0 : ℝ) < J + S ζ := add_pos_of_pos_of_nonneg hJ0 hS1
  have hz : ζ ^ 2 = (q ζ ^ 2 - 1) * ν ζ ^ 2 := by
    rw [hqq]
    field_simp
    ring
  have hnν : (n : ℝ) - ν ζ = ζ ^ 2 / (J + S ζ) := by
    rw [eq_div_iff hJS.ne', hν]
    linear_combination -hSS
  rw [hE]
  have hx : ζ ^ 4 = (ζ ^ 2) ^ 2 := by ring
  have hsecond : (n : ℝ) + ν ζ
      = (n - ν ζ) * (n + ν ζ) * (J + S ζ) / ζ ^ 2 := by
    rw [hnν]
    field_simp
  simp only [hg]
  rw [hsecond, hx, hz]
  have hq2 : q ζ ^ 2 - 1 ≠ 0 := by
    rw [hqq, add_sub_cancel_left]
    positivity
  have hqm : q ζ - 1 ≠ 0 := by
    intro h
    apply hq2
    rw [sub_eq_zero.1 h, one_pow, sub_self]
  have hfac : q ζ ^ 2 - 1 = (q ζ - 1) * (q ζ + 1) := by ring
  rw [hfac]
  field_simp
  ring

/-- **Bohr's levels**: `(E(n, J) - M)/ζ² → -M/(2n²)`. -/
theorem tendsto_diracAtomEnergy_bohr (M : ℝ) (hJ : 1 ≤ J) (hJn : J ≤ n) :
    Tendsto (fun ζ => (diracAtomEnergy M ζ n J - M) / ζ ^ 2) (𝓝[≠] 0)
      (𝓝 (-(M / (2 * n ^ 2)))) := by
  have h1 := tendsto_diracAtomEnergy_fineStructure M hJ hJn
  have h2 : Tendsto (fun ζ : ℝ => ζ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have h := ((continuous_pow 2).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    rwa [zero_pow two_ne_zero] at h
  have h3 := (h1.mul h2).sub_const (M / (2 * n ^ 2))
  rw [mul_zero, zero_sub] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ζ (hζ : ζ ≠ 0)
  field_simp
  ring

/-- Sommerfeld's energy is proportional to the mass. -/
theorem diracAtomEnergy_mul (M ζ : ℝ) (n J : ℕ) :
    diracAtomEnergy M ζ n J = M * diracAtomEnergy 1 ζ n J := by
  rw [diracAtomEnergy, diracAtomEnergy, sommerfeldEnergy, sommerfeldEnergy, mul_one_div]

/-- **The nonrelativistic limit**: with `ħ` and `c` restored, the mass is `M c²` and
`ζ = κ/(ħ c)`, and `E(n, J) - M c²` tends to the level `E_n` of Schrödinger's atom
(`HydrogenAtom.energyLevel`) for `c → ∞`. -/
theorem tendsto_diracAtomEnergy_nonrelativistic (o : HydrogenAtom) (hJ : 1 ≤ J) (hJn : J ≤ n) :
    Tendsto (fun c => diracAtomEnergy (o.mass * c ^ 2) (o.coupling / (o.hbar * c)) n J
      - o.mass * c ^ 2) atTop (𝓝 (o.energyLevel n)) := by
  rcases eq_or_ne o.coupling 0 with hκ | hκ
  · simp [hκ, diracAtomEnergy, sommerfeldEnergy, HydrogenAtom.energyLevel,
      HydrogenAtom.groundStateEnergy]
  have hħ := o.hbar_pos.ne'
  have hζ : Tendsto (fun c => o.coupling / (o.hbar * c)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop o.hbar_pos)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    exact div_ne_zero hκ (mul_ne_zero hħ hc.ne')
  have h := ((tendsto_diracAtomEnergy_bohr 1 hJ hJn).comp hζ).const_mul
    (o.mass * o.coupling ^ 2 / o.hbar ^ 2)
  have hE : o.mass * o.coupling ^ 2 / o.hbar ^ 2 * -(1 / (2 * (n : ℝ) ^ 2))
      = o.energyLevel n := by
    rw [HydrogenAtom.energyLevel, HydrogenAtom.groundStateEnergy]
    ring
  rw [hE] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  have hc' := hc.ne'
  rw [Function.comp_apply, diracAtomEnergy_mul (o.mass * c ^ 2)]
  field_simp

/-- **The splitting of the level `n`**: `E(n, K) - E(n, J)` is `(M ζ⁴/(2n³)) (1/J - 1/K)` to
leading order. -/
theorem tendsto_diracAtomEnergy_splitting (M : ℝ) {K : ℕ} (hJ : 1 ≤ J) (hJn : J ≤ n)
    (hK : 1 ≤ K) (hKn : K ≤ n) :
    Tendsto (fun ζ => (diracAtomEnergy M ζ n K - diracAtomEnergy M ζ n J) / ζ ^ 4) (𝓝[≠] 0)
      (𝓝 (M / (2 * n ^ 3) * (1 / J - 1 / K))) := by
  have h := (tendsto_diracAtomEnergy_fineStructure M hK hKn).sub
    (tendsto_diracAtomEnergy_fineStructure M hJ hJn)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hl : -(M / (2 * n ^ 4) * (n / K - 3 / 4)) - -(M / (2 * n ^ 4) * (n / J - 3 / 4))
      = M / (2 * n ^ 3) * (1 / J - 1 / K) := by
    field_simp
    ring
  rw [hl] at h
  refine h.congr fun ζ => ?_
  rw [← sub_div]
  congr 1
  ring

/-! ### The level `n = 2` -/

/-- `E(2, 2) = M √(1 - ζ²/4)`: the states `2p_{3/2}`. -/
theorem diracAtomEnergy_two_two (hζ : ζ ^ 2 < 4) :
    diracAtomEnergy M ζ 2 2 = M * √(1 - ζ ^ 2 / 4) := by
  have h : 0 < 4 - ζ ^ 2 := sub_pos.2 hζ
  have h4 : ((2 : ℕ) : ℝ) ^ 2 = 4 := by norm_num
  rw [diracAtomEnergy, sub_self, zero_add, h4, sommerfeldEnergy_eq (Real.sqrt_pos.2 h),
    Real.sq_sqrt h.le, sub_add_cancel]
  have h2 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have h3 : √(1 - ζ ^ 2 / 4) = √(4 - ζ ^ 2) / 2 := by
    rw [← h2, ← Real.sqrt_div h.le]
    congr 1
    ring
  rw [h2, h3, mul_div_assoc]

/-- `E(2, 1) = M √((1 + √(1 - ζ²))/2)`: the states `2s_{1/2}` and `2p_{1/2}`. -/
theorem diracAtomEnergy_two_one (hζ : ζ ^ 2 < 1) :
    diracAtomEnergy M ζ 2 1 = M * √((1 + √(1 - ζ ^ 2)) / 2) := by
  set S := √(1 - ζ ^ 2) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hSS : S ^ 2 = 1 - ζ ^ 2 := Real.sq_sqrt (sub_nonneg.2 hζ.le)
  have hν : 0 < 1 + S := add_pos_of_pos_of_nonneg one_pos hS0
  have h21 : ((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) + √(((1 : ℕ) : ℝ) ^ 2 - ζ ^ 2) = 1 + S := by
    rw [Nat.cast_one, one_pow, Nat.cast_ofNat, ← hS]
    ring
  have h1 : (1 + S) ^ 2 + ζ ^ 2 = 2 * (1 + S) := by linear_combination hSS
  have h2 : √((1 + S) / 2) = (1 + S) / √(2 * (1 + S)) := by
    have h3 : 0 < √(2 * (1 + S)) := Real.sqrt_pos.2 (by positivity)
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (div_nonneg hν.le h3.le), div_pow,
      Real.sq_sqrt (by positivity)]
    field_simp
  rw [diracAtomEnergy, h21, sommerfeldEnergy_eq hν, h1, h2, mul_div_assoc]

/-- **The splitting of the level `n = 2`**, with explicit bounds:
`M ζ⁴/32 ≤ E(2, 2) - E(2, 1) ≤ M ζ⁴/(32 (1 - ζ²)²)`. -/
theorem diracAtomEnergy_two_splitting_bounds (hM : 0 ≤ M) (hζ : ζ ^ 2 < 1) :
    M * ζ ^ 4 / 32 ≤ diracAtomEnergy M ζ 2 2 - diracAtomEnergy M ζ 2 1 ∧
      diracAtomEnergy M ζ 2 2 - diracAtomEnergy M ζ 2 1
        ≤ M * ζ ^ 4 / (32 * (1 - ζ ^ 2) ^ 2) := by
  rw [diracAtomEnergy_two_two (by linarith), diracAtomEnergy_two_one hζ]
  have hx0 : 0 ≤ ζ ^ 2 := sq_nonneg _
  have hx1 : 0 < 1 - ζ ^ 2 := sub_pos.2 hζ
  set S := √(1 - ζ ^ 2) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hSS : S ^ 2 = 1 - ζ ^ 2 := Real.sq_sqrt hx1.le
  have hS1 : S ≤ 1 := by
    rw [hS, Real.sqrt_le_one]
    linarith
  have hS2 : 1 - ζ ^ 2 ≤ S := by nlinarith
  set a := √(1 - ζ ^ 2 / 4) with ha
  set b := √((1 + S) / 2) with hb
  have haa : a ^ 2 = 1 - ζ ^ 2 / 4 := Real.sq_sqrt (by linarith)
  have hbb : b ^ 2 = (1 + S) / 2 := Real.sq_sqrt (by linarith)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha1 : a ≤ 1 := by
    rw [ha, Real.sqrt_le_one]
    linarith
  have hb1 : b ≤ 1 := by
    rw [hb, Real.sqrt_le_one]
    linarith
  have ha2 : 1 - ζ ^ 2 ≤ a := by nlinarith
  have hb2 : 1 - ζ ^ 2 ≤ b := by nlinarith
  -- `(a - b) (a + b) (1 - ζ²/2 + S) = ζ⁴/8`
  have hkey : (a - b) * ((a + b) * (1 - ζ ^ 2 / 2 + S)) = ζ ^ 4 / 8 := by
    have h1 : (a - b) * (a + b) = (1 - ζ ^ 2 / 2 - S) / 2 := by
      linear_combination haa - hbb
    rw [← mul_assoc, h1]
    linear_combination -(1 / 2 : ℝ) * hSS
  set D := (a + b) * (1 - ζ ^ 2 / 2 + S) with hD
  have hD1 : D ≤ 4 := by
    have h1 : 1 - ζ ^ 2 / 2 + S ≤ 2 := by linarith
    have h2 := mul_le_mul (add_le_add ha1 hb1) h1 (by linarith) (by norm_num)
    rw [← hD] at h2
    linarith
  have hD2 : 4 * (1 - ζ ^ 2) ^ 2 ≤ D := by
    have h1 : 2 * (1 - ζ ^ 2) ≤ 1 - ζ ^ 2 / 2 + S := by linarith
    have h2 := mul_le_mul (add_le_add ha2 hb2) h1 (by linarith) (add_nonneg ha0 hb0)
    rw [← hD] at h2
    linear_combination h2
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD2
  have hab : a - b = ζ ^ 4 / 8 / D := (eq_div_iff hD0.ne').2 hkey
  have h4 : 0 ≤ ζ ^ 4 := by positivity
  rw [← mul_sub, hab, mul_div_assoc M, mul_div_assoc M]
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ hM
    rw [div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) h4
  · refine mul_le_mul_of_nonneg_left ?_ hM
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) h4

end PhysicsMath.ParticlePhysics.DiracEquation
