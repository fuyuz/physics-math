module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Recombination through defects: Shockley, Read and Hall

A defect with one level in the gap is empty or holds one electron; `f` is the fraction that holds
one. It captures electrons at the rate `c_n n (1 - f)` and emits them at `c_n n₁ f`, captures holes
at `c_p p f` and emits them at `c_p p₁ (1 - f)`. In equilibrium, `np = n_i²`, each process balances
its reverse (detailed balance), which fixes the emission rates with `n₁ p₁ = n_i²`. In a steady
state both carriers are captured at the same net rate, so

`f = (c_n n + c_p p₁)/(c_n (n + n₁) + c_p (p + p₁))`,
`U = (np - n_i²)/(τ_p (n + n₁) + τ_n (p + p₁))`, `τ_n = 1/(c_n N)`, `τ_p = 1/(c_p N)`,

`N` the density of the defects. For equal lifetimes a level in the middle of the gap recombines
fastest, for few minority carriers `U = Δ/τ`, and where `np = n_i² e^v`, as in the depletion layer
of a junction under the voltage `v = eV/T`, `U ≤ n_i (e^{v/2} - 1)/(2τ)`: the dependence
`e^{eV/(2T)}` of a real diode at small voltage (ideality factor 2).

## Physical assumptions
- One kind of defect with one level, capture at a rate proportional to the density of the free
  carriers, non-degenerate carriers, a steady state of the defects: inputs.
- Detailed balance in equilibrium.

## Main definitions
- `electronCapture`, `holeCapture`, `trapOccupation`, `recombinationRate`

## Main results
- `electronCapture_eq_holeCapture_iff`, `trapOccupation_mem`
- `capture_eq_recombinationRate`: **the rate of Shockley, Read and Hall**
- `recombinationRate_pos_iff`, `abs_recombinationRate_le_middle`,
  `tendsto_recombinationRate_minority`
- `recombinationRate_junction_le`, `recombinationRate_junction_middle`

## References
- W. Shockley, W. T. Read, *Statistics of the Recombinations of Holes and Electrons*, Phys. Rev.
  **87**, 835 (1952), doi 10.1103/PhysRev.87.835
- R. N. Hall, *Electron-Hole Recombination in Germanium*, Phys. Rev. **87**, 387 (1952),
  doi 10.1103/PhysRev.87.387
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Semiconductors

open Real Filter
open scoped Topology

/-- The net rate at which one defect captures electrons, `c_n (n (1 - f) - n₁ f)`. -/
def electronCapture (cn n1 n f : ℝ) : ℝ := cn * (n * (1 - f) - n1 * f)

/-- The net rate at which one defect captures holes, `c_p (p f - p₁ (1 - f))`. -/
def holeCapture (cp p1 p f : ℝ) : ℝ := cp * (p * f - p1 * (1 - f))

/-- The stationary fraction of the defects that hold an electron. -/
noncomputable def trapOccupation (cn cp n1 p1 n p : ℝ) : ℝ :=
  (cn * n + cp * p1) / (cn * (n + n1) + cp * (p + p1))

/-- The rate `(np - n₁p₁)/(τ_p (n + n₁) + τ_n (p + p₁))`. -/
noncomputable def recombinationRate (τn τp n1 p1 n p : ℝ) : ℝ :=
  (n * p - n1 * p1) / (τp * (n + n1) + τn * (p + p1))

variable {cn cp n1 p1 n p f N τ τn τp ni v : ℝ}

private theorem denominator_pos (hcn : 0 < cn) (hcp : 0 < cp) (hn1 : 0 < n1) (hp1 : 0 < p1)
    (hn : 0 ≤ n) (hp : 0 ≤ p) : 0 < cn * (n + n1) + cp * (p + p1) :=
  add_pos (mul_pos hcn (add_pos_of_nonneg_of_pos hn hn1))
    (mul_pos hcp (add_pos_of_nonneg_of_pos hp hp1))

/-- **The stationary occupation**: both carriers are captured at the same net rate exactly for
`f = (c_n n + c_p p₁)/(c_n (n + n₁) + c_p (p + p₁))`. -/
theorem electronCapture_eq_holeCapture_iff
    (h : cn * (n + n1) + cp * (p + p1) ≠ 0) :
    electronCapture cn n1 n f = holeCapture cp p1 p f ↔ f = trapOccupation cn cp n1 p1 n p := by
  rw [trapOccupation, eq_div_iff h, electronCapture, holeCapture]
  constructor <;> intro e <;> linear_combination -e

/-- The occupation is a fraction. -/
theorem trapOccupation_mem (hcn : 0 < cn) (hcp : 0 < cp) (hn1 : 0 < n1) (hp1 : 0 < p1)
    (hn : 0 ≤ n) (hp : 0 ≤ p) : trapOccupation cn cp n1 p1 n p ∈ Set.Icc 0 1 := by
  have d := denominator_pos hcn hcp hn1 hp1 hn hp
  refine ⟨div_nonneg (by positivity) d.le, (div_le_one d).2 ?_⟩
  have := mul_nonneg hcn.le hn1.le
  have := mul_nonneg hcp.le hp
  linarith

/-- **The rate of Shockley, Read and Hall**: `N` defects per volume capture, in the steady state,
`(np - n₁p₁)/(τ_p (n + n₁) + τ_n (p + p₁))` electrons, and as many holes, per volume and time. -/
theorem capture_eq_recombinationRate (hcn : 0 < cn) (hcp : 0 < cp) (hn1 : 0 < n1) (hp1 : 0 < p1)
    (hn : 0 ≤ n) (hp : 0 ≤ p) (hN : N ≠ 0)
    (stationary : electronCapture cn n1 n f = holeCapture cp p1 p f) :
    N * electronCapture cn n1 n f
      = recombinationRate (cn * N)⁻¹ (cp * N)⁻¹ n1 p1 n p := by
  have d := (denominator_pos hcn hcp hn1 hp1 hn hp).ne'
  rw [(electronCapture_eq_holeCapture_iff d).1 stationary]
  have e : (cp * N)⁻¹ * (n + n1) + (cn * N)⁻¹ * (p + p1)
      = (cn * (n + n1) + cp * (p + p1)) / (cn * cp * N) := by
    field_simp
  rw [recombinationRate, e, electronCapture, trapOccupation, div_div_eq_mul_div]
  field_simp
  ring

private theorem rate_denominator_pos (hτn : 0 < τn) (hτp : 0 < τp) (hn1 : 0 < n1) (hp1 : 0 < p1)
    (hn : 0 ≤ n) (hp : 0 ≤ p) : 0 < τp * (n + n1) + τn * (p + p1) :=
  denominator_pos hτp hτn hn1 hp1 hn hp

/-- **Carriers recombine where there are too many and are generated where there are too few.** -/
theorem recombinationRate_pos_iff (hτn : 0 < τn) (hτp : 0 < τp) (hn1 : 0 < n1) (hp1 : 0 < p1)
    (hn : 0 ≤ n) (hp : 0 ≤ p) :
    0 < recombinationRate τn τp n1 p1 n p ↔ n1 * p1 < n * p := by
  rw [recombinationRate, div_pos_iff_of_pos_right (rate_denominator_pos hτn hτp hn1 hp1 hn hp),
    sub_pos]

/-- `2 n_i ≤ n₁ + p₁` for `n₁ p₁ = n_i²`. -/
private theorem two_mul_le_add {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * b = c ^ 2) : 2 * c ≤ a + b := by
  refine le_of_sq_le_sq ?_ (add_nonneg ha hb)
  nlinarith [sq_nonneg (a - b)]

/-- **A level in the middle of the gap recombines fastest**: for equal lifetimes and given
densities of the carriers, `|U|` is largest for `n₁ = p₁ = n_i`. -/
theorem abs_recombinationRate_le_middle (hτ : 0 < τ) (hni : 0 < ni) (hn1 : 0 < n1)
    (hp1 : 0 < p1) (h : n1 * p1 = ni ^ 2) (hn : 0 ≤ n) (hp : 0 ≤ p) :
    |recombinationRate τ τ n1 p1 n p| ≤ |recombinationRate τ τ ni ni n p| := by
  have d1 := rate_denominator_pos hτ hτ hn1 hp1 hn hp
  have d2 := rate_denominator_pos hτ hτ hni hni hn hp
  have le := two_mul_le_add hn1.le hp1.le h
  rw [recombinationRate, recombinationRate, abs_div, abs_div, abs_of_pos d1, abs_of_pos d2, h,
    ← sq]
  exact div_le_div_of_nonneg_left (abs_nonneg _) d2
    ((le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left
      (show n + p + 2 * ni ≤ n + p + (n1 + p1) by linarith) hτ.le).trans_eq (by ring)))

/-- **Few minority carriers live for the time `τ_p`**: in an n-type crystal with the density `M` of
electrons and `n_i²/M + Δ` holes, `U → Δ/τ_p` as `M → ∞`. -/
theorem tendsto_recombinationRate_minority (hτp : τp ≠ 0) (τn n1 p1 ni Δ : ℝ)
    (h : n1 * p1 = ni ^ 2) :
    Tendsto (fun M => recombinationRate τn τp n1 p1 M (ni ^ 2 / M + Δ)) atTop (𝓝 (Δ / τp)) := by
  have inv : Tendsto (fun M : ℝ => M⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have lim : Tendsto (fun M : ℝ => Δ / (τp * (1 + n1 * M⁻¹)
      + τn * ((ni ^ 2 * M⁻¹ + Δ + p1) * M⁻¹))) atTop
      (𝓝 (Δ / (τp * (1 + n1 * 0) + τn * ((ni ^ 2 * 0 + Δ + p1) * 0)))) :=
    tendsto_const_nhds.div ((((inv.const_mul n1).const_add 1).const_mul τp).add
      (((((inv.const_mul _).add_const Δ).add_const p1).mul inv).const_mul τn))
      (by simpa using hτp)
  simp only [mul_zero, add_zero, mul_one] at lim
  refine lim.congr' ((eventually_gt_atTop 0).mono fun M hM => ?_)
  have := hM.ne'
  have num : M * (ni ^ 2 / M + Δ) - n1 * p1 = M * Δ := by
    rw [h]
    field_simp
    ring
  have den : τp * (M + n1) + τn * (ni ^ 2 / M + Δ + p1)
      = M * (τp * (1 + n1 * M⁻¹) + τn * ((ni ^ 2 * M⁻¹ + Δ + p1) * M⁻¹)) := by
    field_simp
  dsimp only
  rw [recombinationRate, num, den, mul_div_mul_left _ _ this]

/-- **In the depletion layer** of a junction, where `np = n_i² e^v`, no level recombines faster
than `n_i (e^{v/2} - 1)/(2τ)`. -/
theorem recombinationRate_junction_le (hτ : 0 < τ) (hni : 0 < ni) (hn1 : 0 < n1) (hp1 : 0 < p1)
    (h : n1 * p1 = ni ^ 2) (hn : 0 ≤ n) (hp : 0 ≤ p) (junction : n * p = ni ^ 2 * exp v)
    (hv : 0 ≤ v) :
    recombinationRate τ τ n1 p1 n p ≤ ni * (exp (v / 2) - 1) / (2 * τ) := by
  have half : exp v = exp (v / 2) ^ 2 := by
    rw [sq, ← exp_add, add_halves]
  have le1 := two_mul_le_add hn1.le hp1.le h
  have le2 := two_mul_le_add (c := ni * exp (v / 2)) hn hp (by rw [junction, half, mul_pow])
  have y1 : 1 ≤ exp (v / 2) := one_le_exp (by linarith)
  have num : n * p - n1 * p1 = ni ^ 2 * (exp (v / 2) - 1) * (exp (v / 2) + 1) := by
    rw [junction, h, half]
    ring
  have num0 : 0 ≤ n * p - n1 * p1 := by
    rw [num]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.2 y1)) (by linarith)
  have low : 0 < τ * (2 * ni * (exp (v / 2) + 1)) := by
    have := exp_pos (v / 2)
    positivity
  have den : τ * (2 * ni * (exp (v / 2) + 1)) ≤ τ * (n + n1) + τ * (p + p1) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hτ.le
  refine (div_le_div_of_nonneg_left num0 low den).trans_eq ?_
  have : exp (v / 2) + 1 ≠ 0 := by positivity
  rw [num]
  field_simp

/-- The bound is reached for a level in the middle of the gap where `n = p = n_i e^{v/2}`. -/
theorem recombinationRate_junction_middle (hτ : τ ≠ 0) (hni : ni ≠ 0) (v : ℝ) :
    recombinationRate τ τ ni ni (ni * exp (v / 2)) (ni * exp (v / 2))
      = ni * (exp (v / 2) - 1) / (2 * τ) := by
  have : exp (v / 2) + 1 ≠ 0 := by positivity
  rw [recombinationRate]
  field_simp
  ring

end PhysicsMath.CondensedMatter.Semiconductors
