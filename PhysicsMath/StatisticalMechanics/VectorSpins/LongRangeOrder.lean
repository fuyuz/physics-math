module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import PhysicsMath.Mathematics.TorusRadius
public import PhysicsMath.StatisticalMechanics.VectorSpins.InfraredBound

/-!
# Long-range order in three dimensions and more

Parseval's identity says that the Fourier modes of the spins share the total weight `L^d`. By the
infrared bound the modes with `k ≠ 0` take at most `(N/β) ∑_{k≠0} 1/E(k)` of it, and in three
dimensions and more this sum is at most `L^d`. The rest is in the mode `k = 0`, the
magnetization `M = L^{-d} ∑_x φ_x`:

`⟨‖M‖²⟩ ≥ 1 - N/β`  for every even `L`.

So for `β > N` the spins order and the correlations do not decay in the mean. For `N ≥ 2` a
continuous symmetry is broken (Fröhlich, Simon, Spencer).

## Physical assumptions
Those of `Basic.lean`: the canonical state of the nearest neighbour energy, the spins being unit
vectors counted with a finite measure `ν`. No symmetry of `ν` is needed here.

## Main results
- `sum_inv_laplaceEigenvalue_le`: `L^{-d} ∑_{k≠0} 1/E(k) ≤ 1` for `d ≥ 3`
- `le_torusMean_norm_sq_magnetization_sum`: the bound with the sum over momenta, in any dimension
- `le_torusMean_norm_sq_magnetization`: **long-range order**, `⟨‖M‖²⟩ ≥ 1 - N/β`
- `torusMean_norm_sq_magnetization_eq`: `⟨‖M‖²⟩ = L^{-d} ∑_x ⟨φ_0 · φ_x⟩`

## Not covered
The best constant: the limit of the momentum sum for `d = 3` is `0.2527`. Absence of order at high
temperature. The quantum case (Dyson, Lieb and Simon). The infinite-volume states.

## References
- J. Fröhlich, B. Simon, T. Spencer, *Infrared bounds, phase transitions and continuous symmetry
  breaking*, Commun. Math. Phys. **50**, 79 (1976)
- F. J. Dyson, E. H. Lieb, B. Simon, *Phase transitions in quantum spin systems with isotropic and
  nonisotropic interactions*, J. Stat. Phys. **18**, 335 (1978)
-/

@[expose] public section

open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace PhysicsMath.StatisticalMechanics.VectorSpins

open PhysicsMath.CondensedMatter.LatticeVibrations PhysicsMath.Mathematics

variable {d L N : ℕ} [NeZero L] {ν : Measure (Spin N)} {β : ℝ}

/-! ### The sum over the momenta -/

/-- One term of the dispersion relation is at least `16 |k_i|² / L²`. -/
private theorem le_sin_sq_latticePoint (k : Site d L) (i : Fin d) :
    16 * ((k i).valMinAbs.natAbs : ℝ) ^ 2 / (L : ℝ) ^ 2
      ≤ 4 * sin (π * latticePoint k i) ^ 2 := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hmem := latticePoint_mem_unitCube k i (Set.mem_univ i)
  set θ := latticePoint k i with hθ
  set m : ℝ := ((k i).valMinAbs.natAbs : ℝ) / L with hm
  have hm0 : 0 ≤ m := by positivity
  have hmin : m = min θ (1 - θ) := by
    have h := ZMod.val_lt (k i)
    rw [hm, hθ, latticePoint, ZMod.valMinAbs_natAbs_eq_min, Nat.cast_min, Nat.cast_sub h.le,
      one_sub_div hL.ne', min_div_div_right hL.le]
  have key : 2 * m ≤ sin (π * θ) := by
    have h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → 2 * t ≤ sin (π * t) := fun t ht0 ht => by
      have h1 := mul_le_sin (mul_nonneg pi_pos.le ht0)
        (by linarith [mul_le_mul_of_nonneg_left ht pi_pos.le])
      rwa [← mul_assoc, div_mul_cancel₀ _ pi_ne_zero] at h1
    rcases le_total θ (1 - θ) with hle | hle
    · rw [hmin, min_eq_left hle]
      exact h θ hmem.1 (by linarith)
    · rw [hmin, min_eq_right hle]
      have h1 := h (1 - θ) (by linarith [hmem.2]) (by linarith)
      rw [mul_one_sub π, sin_pi_sub] at h1
      exact h1
  have h2 := pow_le_pow_left₀ (mul_nonneg zero_le_two hm0) key 2
  calc 16 * ((k i).valMinAbs.natAbs : ℝ) ^ 2 / (L : ℝ) ^ 2 = 4 * (2 * m) ^ 2 := by
        rw [hm]
        ring
    _ ≤ 4 * sin (π * θ) ^ 2 := mul_le_mul_of_nonneg_left h2 four_pos.le

/-- `E(k) ≥ 16 |k|² / L²` with the maximum norm. -/
private theorem le_laplaceEigenvalue (k : Site d L) :
    16 * (torusRadius k : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ laplaceEigenvalue k := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : torusRadius k = 0 := torusRadius_eq_zero_iff.2 (Subsingleton.elim _ _)
    simp [this, laplaceEigenvalue]
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup (univ : Finset (Fin d)) univ_nonempty
    fun i => (k i).valMinAbs.natAbs
  rw [torusRadius, hi]
  exact (le_sin_sq_latticePoint k i).trans
    (single_le_sum (f := fun i => 4 * sin (π * latticePoint k i) ^ 2)
      (fun _ _ => by positivity) (mem_univ i))

private theorem inv_laplaceEigenvalue_le (k : Site d L) :
    (laplaceEigenvalue k)⁻¹ ≤ (L : ℝ) ^ 2 / 16 * ((torusRadius k : ℝ) ^ 2)⁻¹ := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  rcases eq_or_ne k 0 with rfl | hk
  · simp [laplaceEigenvalue, latticePoint, torusRadius_zero]
  have hr : (0 : ℝ) < torusRadius k := Nat.cast_pos.2
    (Nat.pos_of_ne_zero fun h => hk (torusRadius_eq_zero_iff.1 h))
  refine (inv_anti₀ (by positivity) (le_laplaceEigenvalue k)).trans_eq ?_
  field_simp

/-- The sum of `1/E(k)`; the term `k = 0` vanishes because `0⁻¹ = 0`. -/
private noncomputable def momentumSum (d L : ℕ) [NeZero L] : ℝ :=
  ∑ k : Site d L, (laplaceEigenvalue k)⁻¹

private theorem momentumSum_three (L : ℕ) [NeZero L] :
    momentumSum 3 L ≤ 13 / 16 * (L : ℝ) ^ 3 := by
  set f : ℕ → ℝ := fun n => ((n : ℝ) ^ 2)⁻¹ with hf
  have h1 : momentumSum 3 L ≤ (L : ℝ) ^ 2 / 16 * ∑ k : Site 3 L, f (torusRadius k) := by
    rw [mul_sum]
    exact sum_le_sum fun k _ => inv_laplaceEigenvalue_le k
  have h2 : ∑ k : Site 3 L, f (torusRadius k) ≤ 13 * (L : ℝ) := by
    refine (sum_torusRadius_le (f := f) fun n => by positivity).trans ?_
    have h0 : f 0 = 0 := by simp [hf]
    have hterm : ∀ n ∈ Icc 1 (L / 2),
        (((2 * n + 1) ^ 3 - (2 * n - 1) ^ 3 : ℕ) : ℝ) * f n ≤ 26 := by
      intro n hn
      have hn1 : 1 ≤ n := (mem_Icc.1 hn).1
      have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn1
      have hc : (((2 * n + 1) ^ 3 - (2 * n - 1) ^ 3 : ℕ) : ℝ) = 24 * (n : ℝ) ^ 2 + 2 := by
        rw [Nat.cast_sub (Nat.pow_le_pow_left (by omega) 3), Nat.cast_pow, Nat.cast_pow,
          Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hc, hf]
      dsimp only
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith [one_le_pow₀ (n := 2) hn']
    rw [h0, zero_add]
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    have : ((L / 2 : ℕ) : ℝ) * 2 ≤ L := by exact_mod_cast Nat.div_mul_le_self L 2
    linarith
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
  ring

private theorem momentumSum_one (L : ℕ) [NeZero L] : momentumSum 1 L ≤ (L : ℝ) ^ 2 / 4 := by
  set f : ℕ → ℝ := fun n => ((n : ℝ) ^ 2)⁻¹ with hf
  have h1 : momentumSum 1 L ≤ (L : ℝ) ^ 2 / 16 * ∑ k : Site 1 L, f (torusRadius k) := by
    rw [mul_sum]
    exact sum_le_sum fun k _ => inv_laplaceEigenvalue_le k
  have h2 : ∑ k : Site 1 L, f (torusRadius k) ≤ 4 := by
    refine (sum_torusRadius_le (f := f) fun n => by positivity).trans ?_
    have h0 : f 0 = 0 := by simp [hf]
    have hterm : ∀ n ∈ Icc 1 (L / 2),
        (((2 * n + 1) ^ 1 - (2 * n - 1) ^ 1 : ℕ) : ℝ) * f n = 2 * f n := by
      intro n hn
      have hn1 : 1 ≤ n := (mem_Icc.1 hn).1
      rw [pow_one, pow_one, show 2 * n + 1 - (2 * n - 1) = 2 by omega, Nat.cast_ofNat]
    have hsq : ∑ n ∈ Icc 1 (L / 2), f n ≤ 2 := by
      have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (L / 2 + 1)
      rw [Nat.cast_zero, zero_add, div_one] at h
      exact h
    rw [h0, zero_add, sum_congr rfl hterm, ← mul_sum]
    linarith
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
  ring

/-- Adding a dimension: `S_{d+1} ≤ L S_d + S_1`. -/
private theorem momentumSum_succ (d L : ℕ) [NeZero L] :
    momentumSum (d + 1) L ≤ L * momentumSum d L + momentumSum 1 L := by
  have hcons : ∀ (m : ZMod L) (k : Site d L), laplaceEigenvalue (Fin.cons m k : Site (d + 1) L)
      = laplaceEigenvalue (fun _ : Fin 1 => m) + laplaceEigenvalue k := by
    intro m k
    simp only [laplaceEigenvalue, latticePoint, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      univ_eq_empty, sum_empty, add_zero]
  have hzero : laplaceEigenvalue (0 : Site d L) = 0 := by simp [laplaceEigenvalue, latticePoint]
  have hsplit : momentumSum (d + 1) L
      = ∑ k : Site d L, ∑ m : ZMod L, (laplaceEigenvalue (Fin.cons m k : Site (d + 1) L))⁻¹ := by
    rw [momentumSum, ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (d + 1) => ZMod L)
      fun k => (laplaceEigenvalue (k : Site (d + 1) L))⁻¹, Fintype.sum_prod_type_right]
    rfl
  have hone : momentumSum 1 L = ∑ m : ZMod L, (laplaceEigenvalue fun _ : Fin 1 => m)⁻¹ :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod L)) _ _ fun k => by
      congr 2
      funext i
      rw [Subsingleton.elim i 0]
      rfl
  have hterm : ∀ k : Site d L, ∑ m : ZMod L,
        (laplaceEigenvalue (Fin.cons m k : Site (d + 1) L))⁻¹
      ≤ L * (laplaceEigenvalue k)⁻¹ + if k = 0 then momentumSum 1 L else 0 := by
    intro k
    split_ifs with hk
    · subst hk
      simp only [hcons, hzero, add_zero, inv_zero, mul_zero, zero_add, hone, le_refl]
    · have hpos := laplaceEigenvalue_pos hk
      rw [add_zero]
      refine (sum_le_sum (g := fun _ => (laplaceEigenvalue k)⁻¹) fun m _ => ?_).trans_eq ?_
      · rw [hcons]
        exact inv_anti₀ hpos (le_add_of_nonneg_left (laplaceEigenvalue_nonneg _))
      · rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [hsplit]
  refine (sum_le_sum fun k _ => hterm k).trans_eq ?_
  rw [sum_add_distrib, ← mul_sum, sum_ite_eq' univ (0 : Site d L), ite_eq_left (mem_univ _)]
  rfl

/-- **The momentum sum is bounded**: `L^{-d} ∑_{k≠0} 1/E(k) ≤ 1` in three dimensions and more. -/
theorem sum_inv_laplaceEigenvalue_le (hd : 3 ≤ d) :
    ((L : ℝ) ^ d)⁻¹ * ∑ k ∈ univ.erase (0 : Site d L), (laplaceEigenvalue k)⁻¹ ≤ 1 := by
  rcases Nat.lt_or_ge L 2 with hL | hL
  · -- on the torus with one site there is no momentum but zero
    obtain rfl : L = 1 := by
      have := NeZero.ne L
      omega
    rw [sum_eq_zero fun k hk => absurd (Subsingleton.elim k 0) (ne_of_mem_erase hk), mul_zero]
    exact zero_le_one
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have key : ∀ m : ℕ, momentumSum (m + 3) L
      ≤ (L : ℝ) ^ (m + 3) * (1 - 3 / (8 * (L : ℝ) ^ (m + 1))) := by
    intro m
    induction m with
    | zero =>
      refine (momentumSum_three L).trans ?_
      have e : (L : ℝ) ^ (0 + 3) * (1 - 3 / (8 * (L : ℝ) ^ (0 + 1)))
          = (L : ℝ) ^ 2 * (L - 3 / 8) := by
        field_simp
        ring
      rw [e]
      have h := mul_le_mul_of_nonneg_left (show 13 / 16 * (L : ℝ) ≤ L - 3 / 8 by linarith)
        (sq_nonneg (L : ℝ))
      linear_combination h
    | succ m ih =>
      have h1 := momentumSum_succ (m + 3) L
      have h2 := mul_le_mul_of_nonneg_left ih hL0.le
      have h3 := momentumSum_one L
      have e : ∀ n : ℕ, (L : ℝ) ^ (n + 3) * (1 - 3 / (8 * (L : ℝ) ^ (n + 1)))
          = (L : ℝ) ^ (n + 3) - 3 / 8 * (L : ℝ) ^ 2 := by
        intro n
        rw [show (L : ℝ) ^ (n + 3) = (L : ℝ) ^ (n + 1) * (L : ℝ) ^ 2 by rw [← pow_add]]
        field_simp
      rw [show m + 1 + 3 = m + 3 + 1 by omega] at *
      refine h1.trans ((add_le_add h2 h3).trans ?_)
      have e' := e (m + 1)
      rw [show m + 1 + 3 = m + 3 + 1 by omega] at e'
      rw [e', e m, pow_succ (L : ℝ) (m + 3)]
      have h4 := mul_le_mul_of_nonneg_right hL' (sq_nonneg (L : ℝ))
      linear_combination (3 / 8 : ℝ) * h4 + (1 / 8 : ℝ) * sq_nonneg (L : ℝ)
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 3 := ⟨d - 3, by omega⟩
  have h1 : ∑ k ∈ univ.erase (0 : Site (m + 3) L), (laplaceEigenvalue k)⁻¹
      = momentumSum (m + 3) L :=
    sum_erase _ (by simp [laplaceEigenvalue, latticePoint])
  rw [h1, inv_mul_le_iff₀ (by positivity), mul_one]
  exact (key m).trans (mul_le_of_le_one_right (by positivity)
    (sub_le_self 1 (by positivity)))

/-! ### Order -/

/-- The mode `k = 0` is the magnetization: `‖φ̂(0)‖² = L^d ‖M‖²`. -/
theorem norm_sq_spinFourier_zero (φ : Site d L → Spin N) :
    ‖spinFourier φ 0‖ ^ 2 = (L : ℝ) ^ d * ‖magnetization φ‖ ^ 2 := by
  have hN : (L : ℝ) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  have h : ∀ j : Fin N, ‖∑ x, (φ x j : ℂ)‖ ^ 2 = (∑ x, φ x) j ^ 2 := fun j => by
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs, WithLp.ofLp_sum,
      Finset.sum_apply]
  have h1 : ∀ x : Site d L, planeWave (0 : Site d L) x = 1 := fun x => by simp [planeWave]
  simp only [norm_sq_spinFourier, h1, map_one, one_mul, h]
  rw [← EuclideanSpace.real_norm_sq_eq, magnetization, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  field_simp

variable [IsFiniteMeasure ν] [NeZero ν]

/-- **The magnetization and the momentum sum**, in any dimension:
`⟨‖M‖²⟩ ≥ 1 - (N/β) L^{-d} ∑_{k≠0} 1/E(k)`. -/
theorem le_torusMean_norm_sq_magnetization_sum (hL : Even L) (hν : ∀ᵐ v ∂ν, ‖v‖ = 1)
    (hβ : 0 < β) :
    1 - N / β * (((L : ℝ) ^ d)⁻¹ * ∑ k ∈ univ.erase (0 : Site d L), (laplaceEigenvalue k)⁻¹)
      ≤ torusMean ν β (fun φ : Site d L → Spin N => ‖magnetization φ‖ ^ 2) := by
  have hN : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) d
  have hE := continuous_torusEnergy (d := d) (L := L) (N := N)
  have htot : ∑ k : Site d L, torusMean ν β (fun φ => ‖spinFourier φ k‖ ^ 2)
      = (L : ℝ) ^ d := by
    simp only [torusMean]
    rw [← spinMean_sum univ hν hE fun k => continuous_norm_sq_spinFourier k,
      spinMean_congr (g := fun _ : Site d L → Spin N => (L : ℝ) ^ d) hν fun φ hφ => ?_,
      spinMean_const hν hE]
    simp only [sum_norm_sq_spinFourier, hφ, one_pow, sum_const, card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
  rw [← add_sum_erase _ _ (mem_univ (0 : Site d L))] at htot
  have h0 : torusMean ν β (fun φ : Site d L → Spin N => ‖spinFourier φ 0‖ ^ 2)
      = (L : ℝ) ^ d * torusMean ν β (fun φ : Site d L → Spin N => ‖magnetization φ‖ ^ 2) := by
    simp only [norm_sq_spinFourier_zero, torusMean, spinMean_const_mul]
  have hrest : ∑ k ∈ univ.erase (0 : Site d L), torusMean ν β (fun φ => ‖spinFourier φ k‖ ^ 2)
      ≤ N / β * ∑ k ∈ univ.erase (0 : Site d L), (laplaceEigenvalue k)⁻¹ := by
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    refine (torusMean_norm_sq_spinFourier_le hL hν hβ (ne_of_mem_erase hk)).trans_eq ?_
    rw [div_mul_eq_div_div, div_eq_mul_inv]
  rw [h0] at htot
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_sub, mul_one, mul_left_comm, mul_inv_cancel_left₀ hN.ne']
  linarith

/-- **Long-range order in three dimensions and more** (Fröhlich, Simon, Spencer):
`⟨‖M‖²⟩ ≥ 1 - N/β` on every torus with `L` even. -/
theorem le_torusMean_norm_sq_magnetization (hd : 3 ≤ d) (hL : Even L) (hν : ∀ᵐ v ∂ν, ‖v‖ = 1)
    (hβ : 0 < β) :
    1 - N / β ≤ torusMean ν β (fun φ : Site d L → Spin N => ‖magnetization φ‖ ^ 2) := by
  refine le_trans ?_ (le_torusMean_norm_sq_magnetization_sum hL hν hβ)
  exact sub_le_sub_left (mul_le_of_le_one_right (by positivity)
    (sum_inv_laplaceEigenvalue_le hd)) 1

omit [NeZero ν] in
/-- **The magnetization and the correlations**: `⟨‖M‖²⟩ = L^{-d} ∑_x ⟨φ_0 · φ_x⟩`. -/
theorem torusMean_norm_sq_magnetization_eq (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) :
    torusMean ν β (fun φ : Site d L → Spin N => ‖magnetization φ‖ ^ 2)
      = ((L : ℝ) ^ d)⁻¹ * ∑ x, torusMean ν β (fun φ : Site d L → Spin N => ⟪φ 0, φ x⟫_ℝ) := by
  have hN : (L : ℝ) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  have hE := continuous_torusEnergy (d := d) (L := L) (N := N)
  have hc : ∀ a b : Site d L, Continuous fun φ : Site d L → Spin N => ⟪φ a, φ b⟫_ℝ :=
    fun a b => (continuous_apply a).inner (continuous_apply b)
  -- translation invariance
  have htr : ∀ a : Site d L, ∑ b, torusMean ν β (fun φ => ⟪φ a, φ b⟫_ℝ)
      = ∑ x, torusMean ν β (fun φ : Site d L → Spin N => ⟪φ 0, φ x⟫_ℝ) := by
    intro a
    symm
    refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => ?_
    have h := torusMean_translate (ν := ν) (β := β) a
      fun φ : Site d L → Spin N => ⟪φ 0, φ x⟫_ℝ
    simp only [zero_add] at h
    exact h.symm
  have hexp : ∀ φ : Site d L → Spin N, ‖magnetization φ‖ ^ 2
      = (((L : ℝ) ^ d)⁻¹ * ((L : ℝ) ^ d)⁻¹) * ∑ a, ∑ b, ⟪φ a, φ b⟫_ℝ := by
    intro φ
    rw [← real_inner_self_eq_norm_sq, magnetization, real_inner_smul_left, real_inner_smul_right,
      sum_inner, mul_assoc]
    simp only [inner_sum]
  simp only [hexp]
  rw [torusMean, spinMean_const_mul, spinMean_sum (F := fun a (φ : Site d L → Spin N) =>
    ∑ b, ⟪φ a, φ b⟫_ℝ) univ hν hE fun a => continuous_finsetSum _ fun b _ => hc a b]
  have h : ∀ a : Site d L,
      spinMean ν torusEnergy β (fun φ : Site d L → Spin N => ∑ b, ⟪φ a, φ b⟫_ℝ)
        = ∑ x, torusMean ν β (fun φ : Site d L → Spin N => ⟪φ 0, φ x⟫_ℝ) := fun a => by
    rw [spinMean_sum univ hν hE fun b => hc a b]
    exact htr a
  simp only [h]
  rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow]
  field_simp

end PhysicsMath.StatisticalMechanics.VectorSpins
