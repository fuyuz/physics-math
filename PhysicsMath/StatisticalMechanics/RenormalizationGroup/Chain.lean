module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Mathematics.SignValue
public import PhysicsMath.Mathematics.TracePower

/-!
# Decimation of the Ising chain

A ring of spins `s = ±1` with the coupling `K = β J` between neighbours and the field `h` (in units
of the temperature, `k_B = 1`) has the weight `exp (∑ (K s_i s_{i+1} + h s_i))`. Summing over
every second spin of a ring of `2N` spins leaves a ring of `N` spins with another coupling and
another field, exactly. This map on the parameters is a renormalization group transformation in
the sense of Kadanoff and Wilson. Without field it sends `tanh K` to `tanh² K`, and blocks of `b`
spins send it to `tanh^b K`. Every finite coupling flows to `K = 0`: the chain has no phase
transition at positive temperature. The correlation length is divided by `b`, and it grows like
`e^{2K}/2` at low temperature.

## Physical assumptions
The energy of the Ising chain is an input that describes the system. The weights are those of
Boltzmann (`Canonical/`); only the sums over configurations are used here.

## Main definitions
- `ringPartitionFunction N K h`, `transferMatrix K h`
- `decimationCoupling`, `decimationField`, `decimationFactor`: the parameters of the thinned ring
- `blockCoupling b K = artanh (tanh^b K)`: the coupling of blocks of `b` spins without field
- `chainCorrelationLength K = -1 / log (tanh K)`

## Main results
- `transferMatrix_sq`: the sum over one spin between two others
- `ringPartitionFunction_two_mul`: `Z_{2N}(K, h) = A^N Z_N(K', h')`
- `tanh_decimationCoupling_zero_field`: `tanh K' = tanh² K` for `h = 0`
- `ringPartitionFunction_block`: `Z_{bN}(K, 0) = A_b^N Z_N(K_b, 0)` with `tanh K_b = tanh^b K`
- `tendsto_iterate_blockCoupling`, `blockCoupling_pos_and_lt`: all couplings flow to `0`
- `chain_end_correlation`: the correlation of the ends of a chain of `n` bonds is `tanh^n K`
- `chainCorrelationLength_blockCoupling`, `tendsto_chainCorrelationLength`

## Not covered
Blocks of spins in a field; the infinite chain.

## References
- L. P. Kadanoff, *Scaling laws for Ising models near T_c*, Physics Physique Fizika 2, 263 (1966)
- K. G. Wilson, *Renormalization group and critical phenomena. I. Renormalization group and the
  Kadanoff scaling picture*, Phys. Rev. B 4, 3174 (1971)
-/

@[expose] public section

open Real Finset Filter Function PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.RenormalizationGroup

/-- A sum over the two values of a spin. -/
theorem sum_spin (f : ℤˣ → ℝ) : ∑ s, f s = f 1 + f (-1) := by
  rw [show (univ : Finset ℤˣ) = {1, -1} from by decide, sum_pair (by decide)]

/-- The partition function of a ring of `N` spins with coupling `K` and field `h`. -/
noncomputable def ringPartitionFunction (N : ℕ) [NeZero N] (K h : ℝ) : ℝ :=
  ∑ s : Fin N → ℤˣ,
    exp (∑ i, (K * (signValue (s i) * signValue (s (i + 1))) + h * signValue (s i)))

/-- The transfer matrix of the chain, with the field shared equally between the two bonds that meet
at a spin. -/
noncomputable def transferMatrix (K h : ℝ) : Matrix ℤˣ ℤˣ ℝ :=
  Matrix.of fun s s' =>
    exp (K * (signValue s * signValue s') + h * (signValue s + signValue s') / 2)

/-- The partition function of the ring is the trace of the `N`-th power of the transfer matrix. -/
theorem ringPartitionFunction_eq_trace (N : ℕ) [NeZero N] (K h : ℝ) :
    ringPartitionFunction N K h = (transferMatrix K h ^ N).trace := by
  rw [trace_pow_eq_sum_cycles, ringPartitionFunction]
  refine sum_congr rfl fun s _ => ?_
  have hshift : ∑ i, signValue (s (i + 1)) = ∑ i, signValue (s i) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin N)) fun i => signValue (s i)
  simp only [transferMatrix, Matrix.of_apply, ← exp_sum, sum_add_distrib, ← sum_div, ← mul_sum,
    hshift]
  congr 1
  ring

/-- The coupling `K' = ¼ log (a b / c²)` of the thinned ring, with `a = 2 cosh (2K + h)`,
`b = 2 cosh (2K - h)` and `c = 2 cosh h`. -/
noncomputable def decimationCoupling (K h : ℝ) : ℝ :=
  (log (2 * cosh (2 * K + h)) + log (2 * cosh (2 * K - h)) - 2 * log (2 * cosh h)) / 4

/-- The field `h' = h + ½ log (a / b)` of the thinned ring. -/
noncomputable def decimationField (K h : ℝ) : ℝ :=
  h + (log (2 * cosh (2 * K + h)) - log (2 * cosh (2 * K - h))) / 2

/-- The factor `A = (a b c²)^{1/4}` for each spin of the thinned ring. -/
noncomputable def decimationFactor (K h : ℝ) : ℝ :=
  exp ((log (2 * cosh (2 * K + h)) + log (2 * cosh (2 * K - h)) + 2 * log (2 * cosh h)) / 4)

/-- **Summing over one spin between two others** gives again a bond of the same form. -/
theorem transferMatrix_sq (K h : ℝ) :
    transferMatrix K h ^ 2
      = decimationFactor K h • transferMatrix (decimationCoupling K h) (decimationField K h) := by
  have hlog : ∀ x, exp (log (2 * cosh x)) = exp x + exp (-x) := fun x => by
    rw [exp_log (mul_pos two_pos (cosh_pos x)), cosh_eq]; ring
  ext s s'
  rw [sq, Matrix.mul_apply, sum_spin, Matrix.smul_apply, smul_eq_mul]
  simp only [transferMatrix, Matrix.of_apply, decimationFactor, decimationCoupling, decimationField]
  rw [← exp_add, ← exp_add, ← exp_add]
  set x := log (2 * cosh (2 * K + h)) with hx
  set y := log (2 * cosh (2 * K - h)) with hy
  set z := log (2 * cosh h) with hz
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or s' with rfl | rfl <;>
    simp only [signValue_one, signValue_neg_one]
  · have : exp ((x + y + 2 * z) / 4 + ((x + y - 2 * z) / 4 * (1 * 1)
        + (h + (x - y) / 2) * (1 + 1) / 2)) = exp x * exp h := by
      rw [← exp_add]; ring_nf
    rw [this, hx, hlog, add_mul, ← exp_add, ← exp_add]
    ring_nf
  · have : exp ((x + y + 2 * z) / 4 + ((x + y - 2 * z) / 4 * (1 * -1)
        + (h + (x - y) / 2) * (1 + -1) / 2)) = exp z := by ring_nf
    rw [this, hz, hlog]
    ring_nf
  · have : exp ((x + y + 2 * z) / 4 + ((x + y - 2 * z) / 4 * (-1 * 1)
        + (h + (x - y) / 2) * (-1 + 1) / 2)) = exp z := by ring_nf
    rw [this, hz, hlog]
    ring_nf
  · have : exp ((x + y + 2 * z) / 4 + ((x + y - 2 * z) / 4 * (-1 * -1)
        + (h + (x - y) / 2) * (-1 + -1) / 2)) = exp y * exp (-h) := by
      rw [← exp_add]; ring_nf
    rw [this, hy, hlog, add_mul, ← exp_add, ← exp_add]
    ring_nf

/-- **Decimation**: the sum over every second spin of a ring of `2N` spins is a ring of `N` spins,
`Z_{2N}(K, h) = A^N Z_N(K', h')`. -/
theorem ringPartitionFunction_two_mul (N : ℕ) [NeZero N] (K h : ℝ) :
    ringPartitionFunction (2 * N) K h = decimationFactor K h ^ N
      * ringPartitionFunction N (decimationCoupling K h) (decimationField K h) := by
  rw [ringPartitionFunction_eq_trace, ringPartitionFunction_eq_trace, pow_mul, transferMatrix_sq,
    smul_pow, Matrix.trace_smul, smul_eq_mul]

/-- Without field the field stays zero. -/
theorem decimationField_zero_field (K : ℝ) : decimationField K 0 = 0 := by
  simp [decimationField]

/-- Without field, `tanh K' = tanh² K`. -/
theorem tanh_decimationCoupling_zero_field (K : ℝ) :
    tanh (decimationCoupling K 0) = tanh K ^ 2 := by
  have hc := cosh_pos (2 * K)
  have hK : decimationCoupling K 0 = log (cosh (2 * K)) / 2 := by
    rw [decimationCoupling, add_zero, sub_zero, cosh_zero, log_mul two_ne_zero hc.ne', mul_one]
    ring
  have hexp : exp (decimationCoupling K 0) ^ 2 = cosh (2 * K) := by
    rw [hK, sq, ← exp_add, add_halves, exp_log hc]
  have h1 : tanh (decimationCoupling K 0) = (cosh (2 * K) - 1) / (cosh (2 * K) + 1) := by
    rw [← hexp, tanh_eq, exp_neg]
    field_simp
  have h2 := cosh_pos K
  rw [h1, tanh_eq_sinh_div_cosh, div_pow, cosh_two_mul, sinh_sq,
    show cosh K ^ 2 + (cosh K ^ 2 - 1) + 1 = 2 * cosh K ^ 2 by ring,
    div_eq_div_iff (by positivity) (by positivity)]
  ring

/-! ### Blocks of `b` spins without field -/

/-- The coupling of blocks of `b` spins: `tanh K_b = tanh^b K`. -/
noncomputable def blockCoupling (b : ℕ) (K : ℝ) : ℝ := artanh (tanh K ^ b)

private theorem tanh_pow_mem {b : ℕ} (hb : b ≠ 0) (K : ℝ) : tanh K ^ b ∈ Set.Ioo (-1 : ℝ) 1 := by
  have h : |tanh K ^ b| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) (abs_tanh_lt_one K) hb
  exact abs_lt.1 h

theorem tanh_blockCoupling {b : ℕ} (hb : b ≠ 0) (K : ℝ) :
    tanh (blockCoupling b K) = tanh K ^ b :=
  tanh_artanh (tanh_pow_mem hb K)

private theorem transferMatrix_zero_field (K : ℝ) (s s' : ℤˣ) :
    transferMatrix K 0 s s' = cosh K * (1 + tanh K * (signValue s * signValue s')) := by
  have h := exp_mul_signValue K (s * s')
  rw [map_mul] at h
  rw [transferMatrix, Matrix.of_apply, zero_mul, zero_div, add_zero, h, tanh_eq_sinh_div_cosh]
  have := cosh_pos K
  field_simp

/-- The sum over the inner spins of a chain of `n + 1` bonds. -/
theorem transferMatrix_pow_apply (K : ℝ) (n : ℕ) (s s' : ℤˣ) :
    (transferMatrix K 0 ^ (n + 1)) s s'
      = cosh K ^ (n + 1) * 2 ^ n * (1 + tanh K ^ (n + 1) * (signValue s * signValue s')) := by
  induction n generalizing s' with
  | zero => simp [transferMatrix_zero_field]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, sum_spin, ih, ih, transferMatrix_zero_field,
      transferMatrix_zero_field]
    simp only [signValue_one, signValue_neg_one]
    ring

/-- A block of `b` bonds acts like one bond with the coupling `K_b`. -/
theorem transferMatrix_pow_block {b : ℕ} (hb : b ≠ 0) (K : ℝ) :
    transferMatrix K 0 ^ b
      = (cosh K ^ b * 2 ^ (b - 1) / cosh (blockCoupling b K))
        • transferMatrix (blockCoupling b K) 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
  ext s s'
  rw [Matrix.smul_apply, smul_eq_mul, transferMatrix_pow_apply, transferMatrix_zero_field,
    tanh_blockCoupling hb, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have := cosh_pos (blockCoupling (n + 1) K)
  field_simp

/-- **Blocks of `b` spins**: `Z_{bN}(K, 0) = A_b^N Z_N(K_b, 0)`. -/
theorem ringPartitionFunction_block (b N : ℕ) [NeZero b] [NeZero N] (K : ℝ) :
    ringPartitionFunction (b * N) K 0
      = (cosh K ^ b * 2 ^ (b - 1) / cosh (blockCoupling b K)) ^ N
        * ringPartitionFunction N (blockCoupling b K) 0 := by
  rw [ringPartitionFunction_eq_trace, ringPartitionFunction_eq_trace, pow_mul,
    transferMatrix_pow_block (NeZero.ne b), smul_pow, Matrix.trace_smul, smul_eq_mul]

/-! ### The flow -/

theorem blockCoupling_zero {b : ℕ} (hb : b ≠ 0) : blockCoupling b 0 = 0 := by
  simp [blockCoupling, hb]

private theorem tanh_iterate_blockCoupling {b : ℕ} (hb : b ≠ 0) (K : ℝ) (n : ℕ) :
    tanh ((blockCoupling b)^[n] K) = tanh K ^ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', tanh_blockCoupling hb, ih, ← pow_mul, pow_succ]

/-- **No transition at positive temperature**: for blocks of at least two spins, every coupling
flows to the fixed point `K = 0` of infinite temperature. -/
theorem tendsto_iterate_blockCoupling {b : ℕ} (hb : 2 ≤ b) (K : ℝ) :
    Tendsto (fun n => (blockCoupling b)^[n] K) atTop (𝓝 0) := by
  have hb0 : b ≠ 0 := by lia
  have h0 : Tendsto (fun n => tanh K ^ b ^ n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_tanh_lt_one K)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by lia : 1 < b))
  have hcont : ContinuousAt artanh 0 :=
    (((continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
      (by norm_num)).sqrt.log (by norm_num))
  have h := hcont.tendsto.comp h0
  rw [artanh_zero] at h
  refine h.congr fun n => ?_
  rw [Function.comp_apply, ← tanh_iterate_blockCoupling hb0, artanh_tanh]

/-- `0 < tanh K` for `0 < K`. -/
theorem tanh_pos_of_pos {K : ℝ} (hK : 0 < K) : 0 < tanh K := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_iff.2 hK) (cosh_pos _)

/-- **The coupling decreases in every step**: `K = 0` attracts and `K = ∞` repels. -/
theorem blockCoupling_pos_and_lt {b : ℕ} (hb : 2 ≤ b) {K : ℝ} (hK : 0 < K) :
    0 < blockCoupling b K ∧ blockCoupling b K < K := by
  have hb0 : b ≠ 0 := by lia
  have ht := tanh_pos_of_pos hK
  have h1 := tanh_lt_one K
  have hmem := tanh_pow_mem hb0 K
  refine ⟨artanh_pos ⟨pow_pos ht b, hmem.2⟩, ?_⟩
  have hlt : tanh K ^ b < tanh K := by
    simpa using pow_lt_pow_right_of_lt_one₀ ht h1 (by lia : 1 < b)
  have h := strictMonoOn_artanh hmem ⟨by linarith, h1⟩ hlt
  rwa [artanh_tanh] at h

/-! ### The correlation length -/

/-- **The correlation of the two ends of a chain** of `n` bonds is `tanh^n K`. The entries of
the power of the transfer matrix are the sums over the inner spins
(`Mathematics.pow_succ_apply_eq_sum_paths`). -/
theorem chain_end_correlation (K : ℝ) (n : ℕ) :
    (∑ s : ℤˣ, ∑ s' : ℤˣ, signValue s * signValue s' * (transferMatrix K 0 ^ n) s s')
      / (∑ s : ℤˣ, ∑ s' : ℤˣ, (transferMatrix K 0 ^ n) s s') = tanh K ^ n := by
  cases n with
  | zero =>
    have h1 : (1 : Matrix ℤˣ ℤˣ ℝ) 1 (-1) = 0 := Matrix.one_apply_ne (by decide)
    have h2 : (1 : Matrix ℤˣ ℤˣ ℝ) (-1) 1 = 0 := Matrix.one_apply_ne (by decide)
    simp only [pow_zero, sum_spin, Matrix.one_apply_eq, h1, h2, signValue_one, signValue_neg_one]
    norm_num
  | succ m => ?_
  simp only [transferMatrix_pow_apply, sum_spin, signValue_one,
    signValue_neg_one]
  have := cosh_pos K
  field_simp
  ring

/-- The correlation length `ξ = -1 / log (tanh K)` in units of the lattice spacing, so that the
correlation at distance `n` is `exp (-n / ξ)`. Meaningful for `K > 0`. -/
noncomputable def chainCorrelationLength (K : ℝ) : ℝ := -1 / log (tanh K)

/-- The correlation at distance `n` is `exp (-n / ξ)`. -/
theorem tanh_pow_eq_exp {K : ℝ} (hK : 0 < K) (n : ℕ) :
    tanh K ^ n = exp (-n / chainCorrelationLength K) := by
  have ht := tanh_pos_of_pos hK
  have h : -(n : ℝ) / chainCorrelationLength K = n * log (tanh K) := by
    rw [chainCorrelationLength, div_div_eq_mul_div]
    ring
  rw [h, exp_natCast_mul, exp_log ht]

/-- **The correlation length is divided by `b`** by blocks of `b` spins. -/
theorem chainCorrelationLength_blockCoupling {b : ℕ} (hb : b ≠ 0) (K : ℝ) :
    chainCorrelationLength (blockCoupling b K) = chainCorrelationLength K / b := by
  rw [chainCorrelationLength, chainCorrelationLength, tanh_blockCoupling hb, log_pow, div_div,
    mul_comm]

/-- At low temperature the correlation length grows like `e^{2K} / 2`. -/
theorem tendsto_chainCorrelationLength :
    Tendsto (fun K => chainCorrelationLength K / (exp (2 * K) / 2)) atTop (𝓝 1) := by
  set F : ℝ → ℝ := fun u => log (1 - u) - log (1 + u) with hF
  have hd : HasDerivAt F (-2) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_sub 1).log (by simp)
    have h2 := ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by simp)
    exact (h1.sub h2).congr_deriv (by norm_num)
  have hu : Tendsto (fun K : ℝ => exp (-(2 * K))) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop two_pos), Eventually.of_forall fun _ => (exp_pos _).ne'⟩
  have h := ((hasDerivAt_iff_tendsto_slope_zero.1 hd).comp hu).inv₀ (by norm_num)
  have h' := h.const_mul (-2)
  rw [show (-2 : ℝ) * (-2)⁻¹ = 1 by norm_num] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  have hu1 : exp (-(2 * K)) < 1 := exp_lt_one_iff.2 (by linarith)
  have hu0 := exp_pos (-(2 * K))
  have htanh : tanh K = (1 - exp (-(2 * K))) / (1 + exp (-(2 * K))) := by
    have h2 : exp (-(2 * K)) = exp (-K) * exp (-K) := by rw [← exp_add]; ring_nf
    rw [tanh_eq, h2, exp_neg]
    have := exp_pos K
    field_simp
  have hlog : log (tanh K) = F (exp (-(2 * K))) := by
    rw [htanh, log_div (by linarith) (by linarith)]
  have h0 : F 0 = 0 := by simp [hF]
  rw [Function.comp_apply, zero_add, h0, sub_zero, smul_eq_mul, ← hlog, chainCorrelationLength,
    exp_neg, inv_inv]
  have := exp_pos (2 * K)
  have hne : log (tanh K) ≠ 0 :=
    (log_neg (tanh_pos_of_pos hK) (tanh_lt_one K)).ne
  field_simp

end PhysicsMath.StatisticalMechanics.RenormalizationGroup
