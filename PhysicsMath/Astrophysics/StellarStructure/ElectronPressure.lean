module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The pressure of cold electrons

In a gas of free electrons at zero temperature all momenta `p = ħk` with `k ≤ k_F` are occupied.
There are two spin states and `V/(2πħ)³` states per unit volume of momentum space, so
`k² dk/π²` states per unit volume with wave numbers in `dk`. With the relativistic energy
`E(k) = √((ħkc)² + (mc²)²)` this gives the number density `n = k_F³/(3π²)`, the energy density
`e(n) = ∫₀^{k_F} E(k) k² dk/π²` and the pressure `P = n e'(n) - e(n)`, which is `-∂E/∂V` at a
fixed number of electrons.

The pressure obeys `P ≤ (ħc/4) (3π²)^{1/3} n^{4/3}`, the value for massless particles, with a
ratio that tends to `1` at high density, and `P ≤ (ħ²/(5m)) (3π²)^{2/3} n^{5/3}`, the value of
nonrelativistic mechanics.

## Physical assumptions
- Independent fermions of spin ½ at zero temperature, with periodic boundary conditions in a large
  box, which give the density of states in momentum space.

## Inputs
The relativistic energy of a free electron.

## Main definitions
- `fermiWaveNumber`, `electronEnergy`, `electronEnergyDensity`, `electronPressure`

## Main results
- `hasDerivAt_electronEnergyDensity`: `e'(n) = E(k_F)`
- `hasDerivAt_energy_volume`: `P = -∂E/∂V`
- `electronPressure_le_ultrarelativistic`, `electronPressure_le_nonrelativistic`
- `tendsto_electronPressure_div`

## Not covered
The interaction of the electrons with each other and with the nuclei, and inverse beta decay.

## References
- S. Chandrasekhar, *The maximum mass of ideal white dwarfs*, Astrophys. J. **74**, 81 (1931)
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Real Topology

namespace PhysicsMath.Astrophysics.StellarStructure

variable {ħ c m n : ℝ}

/-- The Fermi wave number `k_F = (3π² n)^{1/3}` of the number density `n`. -/
noncomputable def fermiWaveNumber (n : ℝ) : ℝ := (3 * π ^ 2 * n) ^ (1 / 3 : ℝ)

/-- The energy `√((ħkc)² + (mc²)²)` of an electron with the momentum `ħk`. -/
noncomputable def electronEnergy (ħ c m k : ℝ) : ℝ := √((ħ * k * c) ^ 2 + (m * c ^ 2) ^ 2)

/-- The energy density `∫₀^{k_F} E(k) k² dk/π²` of cold electrons with the number density `n`. -/
noncomputable def electronEnergyDensity (ħ c m n : ℝ) : ℝ :=
  ∫ k in (0 : ℝ)..fermiWaveNumber n, k ^ 2 / π ^ 2 * electronEnergy ħ c m k

/-- The pressure `P = n e'(n) - e(n)` of cold electrons. -/
noncomputable def electronPressure (ħ c m n : ℝ) : ℝ :=
  n * deriv (electronEnergyDensity ħ c m) n - electronEnergyDensity ħ c m n

theorem fermiWaveNumber_nonneg (hn : 0 ≤ n) : 0 ≤ fermiWaveNumber n :=
  Real.rpow_nonneg (by positivity) _

theorem fermiWaveNumber_pow_three (hn : 0 ≤ n) : fermiWaveNumber n ^ 3 = 3 * π ^ 2 * n := by
  rw [fermiWaveNumber, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

/-- The occupied states up to `k_F` give the number density `n`. -/
theorem integral_states_eq (hn : 0 ≤ n) :
    ∫ k in (0 : ℝ)..fermiWaveNumber n, k ^ 2 / π ^ 2 = n := by
  rw [intervalIntegral.integral_div, integral_pow]
  norm_num [fermiWaveNumber_pow_three hn]
  have := Real.pi_pos.ne'
  field_simp

@[fun_prop]
theorem continuous_electronEnergy : Continuous (electronEnergy ħ c m) := by
  unfold electronEnergy
  fun_prop

/-- **The chemical potential is the Fermi energy**: `e'(n) = E(k_F)`. -/
theorem hasDerivAt_electronEnergyDensity (hn : 0 < n) :
    HasDerivAt (electronEnergyDensity ħ c m)
      (electronEnergy ħ c m (fermiWaveNumber n)) n := by
  have hc : Continuous fun k => k ^ 2 / π ^ 2 * electronEnergy ħ c m k := by fun_prop
  have hk : HasDerivAt fermiWaveNumber (π ^ 2 / fermiWaveNumber n ^ 2) n := by
    have h3 : (0 : ℝ) < 3 * π ^ 2 * n := by positivity
    refine (((hasDerivAt_id n).const_mul (3 * π ^ 2)).rpow_const (p := 1 / 3)
      (Or.inl h3.ne')).congr_deriv ?_
    have h : (3 * π ^ 2 * n) ^ (1 / 3 - 1 : ℝ) = (fermiWaveNumber n ^ 2)⁻¹ := by
      rw [fermiWaveNumber, ← Real.rpow_mul_natCast h3.le, ← Real.rpow_neg h3.le]
      norm_num
    rw [id_eq, h]
    ring
  have h := (hc.integral_hasStrictDerivAt 0 (fermiWaveNumber n)).hasDerivAt.comp n hk
  refine h.congr_deriv ?_
  have hq : fermiWaveNumber n ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have := Real.pi_pos.ne'
  field_simp

/-- `P = ∫₀^{k_F} (E(k_F) - E(k)) k² dk/π²`. -/
theorem electronPressure_eq (hn : 0 ≤ n) :
    electronPressure ħ c m n = ∫ k in (0 : ℝ)..fermiWaveNumber n,
      k ^ 2 / π ^ 2 * (electronEnergy ħ c m (fermiWaveNumber n) - electronEnergy ħ c m k) := by
  have h : n * deriv (electronEnergyDensity ħ c m) n
      = n * electronEnergy ħ c m (fermiWaveNumber n) := by
    rcases hn.eq_or_lt with rfl | h
    · simp
    rw [(hasDerivAt_electronEnergyDensity h).deriv]
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_mul_const, integral_states_eq hn, electronPressure, h,
    electronEnergyDensity]

/-- **The pressure is `-∂E/∂V`** at a fixed number `N` of electrons in the volume `V`. -/
theorem hasDerivAt_energy_volume {N V : ℝ} (hN : 0 < N) (hV : 0 < V) :
    HasDerivAt (fun V => V * electronEnergyDensity ħ c m (N / V))
      (-electronPressure ħ c m (N / V)) V := by
  have hd := hasDerivAt_electronEnergyDensity (ħ := ħ) (c := c) (m := m) (div_pos hN hV)
  have h := (hasDerivAt_id V).fun_mul (hd.comp V ((hasDerivAt_inv hV.ne').const_mul N))
  refine h.congr_deriv ?_
  rw [electronPressure, hd.deriv, Function.comp_apply, id_eq]
  field_simp
  ring

/-! ### Bounds -/

private theorem integral_pressure_le {q : ℝ} (hq : 0 ≤ q) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ k ∈ Icc 0 q, f k ≤ g k) :
    ∫ k in (0 : ℝ)..q, k ^ 2 / π ^ 2 * f k ≤ ∫ k in (0 : ℝ)..q, k ^ 2 / π ^ 2 * g k :=
  intervalIntegral.integral_mono_on hq (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun k hk =>
      mul_le_mul_of_nonneg_left (h k hk) (by positivity)

private theorem integral_linear (q a b : ℝ) :
    ∫ k in (0 : ℝ)..q, k ^ 2 / π ^ 2 * (a * (q - k) - b)
      = (a * q ^ 4 / 12 - b * q ^ 3 / 3) / π ^ 2 := by
  have e : (fun k : ℝ => k ^ 2 / π ^ 2 * (a * (q - k) - b))
      = fun k => (a * q - b) / π ^ 2 * k ^ 2 - a / π ^ 2 * k ^ 3 := by
    funext k
    ring
  rw [e, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  push_cast
  ring

private theorem ultrarelativistic_eq (ħ c : ℝ) (hn : 0 ≤ n) :
    ħ * c / 4 * (3 * π ^ 2) ^ (1 / 3 : ℝ) * n ^ (4 / 3 : ℝ)
      = ħ * c * fermiWaveNumber n ^ 4 / (12 * π ^ 2) := by
  have h : fermiWaveNumber n ^ 4 = 3 * π ^ 2 * ((3 * π ^ 2) ^ (1 / 3 : ℝ) * n ^ (4 / 3 : ℝ)) := by
    have e : n ^ (4 / 3 : ℝ) = n * n ^ (1 / 3 : ℝ) := by
      rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num,
        Real.rpow_add_of_nonneg hn zero_le_one (by norm_num), Real.rpow_one]
    rw [pow_succ, fermiWaveNumber_pow_three hn, fermiWaveNumber,
      Real.mul_rpow (by positivity) hn, e]
    ring
  rw [h]
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- **The pressure of cold electrons is at most that of massless particles**:
`P ≤ (ħc/4) (3π²)^{1/3} n^{4/3}`. -/
theorem electronPressure_le_ultrarelativistic (hħ : 0 ≤ ħ) (hc : 0 ≤ c) (hn : 0 ≤ n) :
    electronPressure ħ c m n
      ≤ ħ * c / 4 * (3 * π ^ 2) ^ (1 / 3 : ℝ) * n ^ (4 / 3 : ℝ) := by
  set q := fermiWaveNumber n with hq
  have hq0 : 0 ≤ q := fermiWaveNumber_nonneg hn
  rw [electronPressure_eq hn, ultrarelativistic_eq ħ c hn, ← hq]
  refine (integral_pressure_le hq0 (g := fun k => ħ * c * (q - k) - 0) (by fun_prop)
    (by fun_prop) fun k hk => ?_).trans_eq (by rw [integral_linear]; ring)
  -- `E` grows at most like `ħck`
  have h1 : ħ * k * c ≤ electronEnergy ħ c m k :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have h2 : 0 ≤ ħ * c * (q - k) := mul_nonneg (mul_nonneg hħ hc) (sub_nonneg.2 hk.2)
  have h3 : electronEnergy ħ c m q ≤ electronEnergy ħ c m k + ħ * c * (q - k) := by
    have hE : 0 ≤ electronEnergy ħ c m k := Real.sqrt_nonneg _
    refine (Real.sqrt_le_left (add_nonneg hE h2)).2 ?_
    have hsq : electronEnergy ħ c m k ^ 2 = (ħ * k * c) ^ 2 + (m * c ^ 2) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have := mul_le_mul_of_nonneg_right h1 h2
    linear_combination 2 * this - hsq
  linarith

/-- **The pressure of cold electrons is at most that of nonrelativistic mechanics**:
`P ≤ (ħ²/(5m)) (3π²)^{2/3} n^{5/3}`. -/
theorem electronPressure_le_nonrelativistic (hc : 0 < c) (hm : 0 < m) (hn : 0 ≤ n) :
    electronPressure ħ c m n
      ≤ ħ ^ 2 / (5 * m) * (3 * π ^ 2) ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ) := by
  set q := fermiWaveNumber n with hq
  have hq0 : 0 ≤ q := fermiWaveNumber_nonneg hn
  have hval : ħ ^ 2 / (5 * m) * (3 * π ^ 2) ^ (2 / 3 : ℝ) * n ^ (5 / 3 : ℝ)
      = ħ ^ 2 * q ^ 5 / (15 * π ^ 2 * m) := by
    have e : n ^ (5 / 3 : ℝ) = n * n ^ (2 / 3 : ℝ) := by
      rw [show (5 / 3 : ℝ) = 1 + 2 / 3 by norm_num,
        Real.rpow_add_of_nonneg hn zero_le_one (by norm_num), Real.rpow_one]
    have h2 : q ^ 2 = (3 * π ^ 2) ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ) := by
      rw [hq, fermiWaveNumber, ← Real.rpow_mul_natCast (by positivity),
        ← Real.mul_rpow (by positivity) hn]
      norm_num
    rw [show q ^ 5 = q ^ 3 * q ^ 2 by ring, h2, hq, fermiWaveNumber_pow_three hn, e]
    have := Real.pi_pos.ne'
    have := hm.ne'
    field_simp
    ring
  rw [electronPressure_eq hn, hval, ← hq]
  refine (integral_pressure_le hq0 (g := fun k => ħ ^ 2 / (2 * m) * (q ^ 2 - k ^ 2))
    (by fun_prop) (by fun_prop) fun k hk => ?_).trans_eq ?_
  · have hmc : 0 < m * c ^ 2 := by positivity
    have hge : ∀ k, m * c ^ 2 ≤ electronEnergy ħ c m k := fun k =>
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    have hsq : ∀ k, electronEnergy ħ c m k ^ 2 = (ħ * k * c) ^ 2 + (m * c ^ 2) ^ 2 := fun k =>
      Real.sq_sqrt (by positivity)
    have hdiff : 0 ≤ ħ ^ 2 / (2 * m) * (q ^ 2 - k ^ 2) :=
      mul_nonneg (by positivity) (sub_nonneg.2 (pow_le_pow_left₀ hk.1 hk.2 2))
    -- `(E_F - E)(E_F + E) = (ħc)² (k_F² - k²)` and `E_F + E ≥ 2mc²`
    have hmul : (electronEnergy ħ c m q - electronEnergy ħ c m k)
          * (electronEnergy ħ c m q + electronEnergy ħ c m k)
        = ħ ^ 2 / (2 * m) * (q ^ 2 - k ^ 2) * (2 * (m * c ^ 2)) := by
      have := hm.ne'
      field_simp
      linear_combination hsq q - hsq k
    refine le_of_mul_le_mul_right (a := electronEnergy ħ c m q + electronEnergy ħ c m k)
      (hmul.trans_le ?_) (by linarith [hge q, hge k])
    exact mul_le_mul_of_nonneg_left (by linarith [hge q, hge k]) hdiff
  · have e : (fun k : ℝ => k ^ 2 / π ^ 2 * (ħ ^ 2 / (2 * m) * (q ^ 2 - k ^ 2)))
        = fun k => ħ ^ 2 / (2 * m) * q ^ 2 / π ^ 2 * k ^ 2
          - ħ ^ 2 / (2 * m) / π ^ 2 * k ^ 4 := by
      funext k
      ring
    rw [e, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    have := Real.pi_pos.ne'
    have := hm.ne'
    push_cast
    field_simp
    ring

/-- At high density the pressure is that of massless particles. -/
theorem tendsto_electronPressure_div (hħ : 0 < ħ) (hc : 0 < c) (hm : 0 ≤ m) :
    Tendsto (fun n => electronPressure ħ c m n
      / (ħ * c / 4 * (3 * π ^ 2) ^ (1 / 3 : ℝ) * n ^ (4 / 3 : ℝ))) atTop (𝓝 1) := by
  have hk : Tendsto fermiWaveNumber atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_id.const_mul_atTop (by positivity))
  have hlow : Tendsto (fun n => 1 - 4 * (m * c ^ 2) / (ħ * c) / fermiWaveNumber n) atTop
      (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop hk (a := 4 * (m * c ^ 2) / (ħ * c)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hq : 0 < fermiWaveNumber n := Real.rpow_pos_of_pos (by positivity) _
    have hpos : 0 < ħ * c / 4 * (3 * π ^ 2) ^ (1 / 3 : ℝ) * n ^ (4 / 3 : ℝ) := by
      rw [ultrarelativistic_eq ħ c hn.le]
      positivity
  swap
  · exact (div_le_one hpos).2 (electronPressure_le_ultrarelativistic hħ.le hc.le hn.le)
  rw [le_div_iff₀ hpos, ultrarelativistic_eq ħ c hn.le, electronPressure_eq hn.le]
  set q := fermiWaveNumber n with hqq
  refine Eq.trans_le (b := ∫ k in (0 : ℝ)..q, k ^ 2 / π ^ 2 * (ħ * c * (q - k) - m * c ^ 2))
    ?_ ?_
  · rw [integral_linear]
    have := hħ.ne'
    have := hc.ne'
    have := hq.ne'
    have := Real.pi_pos.ne'
    field_simp
    ring
  refine integral_pressure_le hq.le (by fun_prop) (by fun_prop) fun k hk => ?_
  have h1 : ħ * q * c ≤ electronEnergy ħ c m q :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have h2 : electronEnergy ħ c m k ≤ ħ * k * c + m * c ^ 2 := by
    have ha : 0 ≤ ħ * k * c := mul_nonneg (mul_nonneg hħ.le hk.1) hc.le
    have hb : 0 ≤ m * c ^ 2 := mul_nonneg hm (sq_nonneg c)
    refine (Real.sqrt_le_left (add_nonneg ha hb)).2 ?_
    have := mul_nonneg ha hb
    linear_combination 2 * this
  linear_combination h1 + h2

end PhysicsMath.Astrophysics.StellarStructure
