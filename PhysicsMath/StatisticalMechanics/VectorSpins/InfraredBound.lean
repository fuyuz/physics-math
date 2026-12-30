module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.CondensedMatter.Electrons.Bloch
public import PhysicsMath.StatisticalMechanics.VectorSpins.GaussianDomination

/-!
# The infrared bound

Gaussian domination `Z(th) ≤ Z(0)` says that the gradient of the spins has sub-Gaussian
fluctuations: `⟨exp (β t A)⟩ ≤ exp (β t² ∑‖∇h‖² / 2)` with `A = ∑ ∇φ · ∇h`. To second order in
`t` this bounds `⟨A²⟩`, and for plane waves `h` it bounds the Fourier transform of the spins,

`⟨‖φ̂(k)‖²⟩ ≤ N / (β E(k))` for `k ≠ 0`,  `E(k) = 2 ∑_i (1 - cos k_i)`,

no more than for the free field: spin waves cannot destroy the order (Fröhlich, Simon, Spencer).

## Physical assumptions
Those of `Basic.lean`: the canonical state of the nearest neighbour energy, the spins being unit
vectors counted with a finite measure `ν`. No symmetry of `ν` is needed.

## Main definitions
- `spinFourier φ k`: `φ̂(k) = L^{-d/2} ∑_x e^{-ik·x} φ_x`, for the wave vector `2πk/L`

## Main results
- `torusMean_exp_gradient_le`: the sub-Gaussian bound
- `torusMean_sq_gradient_le`: `⟨(∑ ∇φ · ∇h)²⟩ ≤ β⁻¹ ∑ ‖∇h‖²`
- `laplaceEigenvalue_eq_sum_cos`: `E(k)` is the eigenvalue of the lattice Laplacian
- `torusMean_norm_sq_spinFourier_le`: **the infrared bound**
- `sum_norm_sq_spinFourier`: Parseval's identity

## References
- J. Fröhlich, B. Simon, T. Spencer, Commun. Math. Phys. **50**, 79 (1976)
-/

@[expose] public section

open MeasureTheory Real Finset Filter
open scoped InnerProductSpace ComplexConjugate Topology

namespace PhysicsMath.StatisticalMechanics.VectorSpins

open PhysicsMath.StatisticalMechanics.GrandCanonical PhysicsMath.CondensedMatter.LatticeVibrations
  PhysicsMath.CondensedMatter.Electrons PhysicsMath.Mathematics

variable {d L N : ℕ} [NeZero L] {ν : Measure (Spin N)} {β : ℝ}

/-- The sum `∑_{x,i} (φ_x - φ_{x+e_i}) · (h_x - h_{x+e_i})` over the bonds. -/
noncomputable def gradientPairing (h φ : Site d L → Spin N) : ℝ :=
  ∑ b : Site d L × Fin d, ⟪φ b.1 - φ (b.1 + step b.2), h b.1 - h (b.1 + step b.2)⟫_ℝ

theorem continuous_gradientPairing (h : Site d L → Spin N) : Continuous (gradientPairing h) := by
  unfold gradientPairing
  fun_prop

/-- For unit spins the sum `∑ ‖φ_x - φ_{x+e_i}‖²` is the energy up to a constant. -/
theorem bondSpread_eq_torusEnergy {φ : Site d L → Spin N} (hφ : ∀ x, ‖φ x‖ = 1) :
    bondSpread φ = 2 * (Fintype.card (Site d L × Fin d) : ℝ) + 2 * torusEnergy φ := by
  have h : ∀ b : Site d L × Fin d, ‖φ b.1 - φ (b.1 + step b.2)‖ ^ 2
      = 2 - 2 * ⟪φ b.1, φ (b.1 + step b.2)⟫_ℝ := fun b => by
    rw [norm_sub_sq_real, hφ, hφ]
    ring
  simp only [bondSpread, h, torusEnergy, spinEnergy, one_mul, sum_sub_distrib, sum_const,
    card_univ, nsmul_eq_mul, ← mul_sum]
  ring

theorem bondSpread_sub_smul (φ h : Site d L → Spin N) (t : ℝ) :
    bondSpread (φ - t • h) = bondSpread φ - 2 * t * gradientPairing h φ
      + t ^ 2 * bondSpread h := by
  have key : ∀ b : Site d L × Fin d,
      ‖(φ - t • h) b.1 - (φ - t • h) (b.1 + step b.2)‖ ^ 2
        = ‖φ b.1 - φ (b.1 + step b.2)‖ ^ 2
          - 2 * t * ⟪φ b.1 - φ (b.1 + step b.2), h b.1 - h (b.1 + step b.2)⟫_ℝ
          + t ^ 2 * ‖h b.1 - h (b.1 + step b.2)‖ ^ 2 := fun b => by
    have e : (φ - t • h) b.1 - (φ - t • h) (b.1 + step b.2)
        = (φ b.1 - φ (b.1 + step b.2)) - t • (h b.1 - h (b.1 + step b.2)) := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_sub]
      abel
    rw [e, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  simp only [bondSpread, gradientPairing, key, sum_add_distrib, sum_sub_distrib, ← mul_sum]

variable [IsFiniteMeasure ν] [NeZero ν]

/-- **The gradient of the spins is sub-Gaussian**: Gaussian domination. -/
theorem torusMean_exp_gradient_le (hL : Even L) (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (hβ : 0 ≤ β)
    (h : Site d L → Spin N) (t : ℝ) :
    torusMean ν β (fun φ => exp (β * t * gradientPairing h φ))
      ≤ exp (β * t ^ 2 * bondSpread h / 2) := by
  set π₀ := Measure.pi fun _ : Site d L => ν with hπ
  set n : ℝ := (Fintype.card (Site d L × Fin d) : ℝ) with hn
  set C := exp (-β * t ^ 2 * bondSpread h / 2) with hC
  have hZ : ∀ s : ℝ, shiftedPartition ν β (s • h)
      = exp (-β * n) * ∫ φ, exp (-β * torusEnergy φ)
        * exp (β * s * gradientPairing h φ - β * s ^ 2 * bondSpread h / 2) ∂π₀ := by
    intro s
    rw [shiftedPartition, ← integral_const_mul, ← hπ]
    refine integral_congr_ae ?_
    filter_upwards [ae_norm_eq_one (V := Site d L) hν] with φ hφ
    rw [← exp_add, ← exp_add, bondSpread_sub_smul, bondSpread_eq_torusEnergy hφ, ← hn]
    congr 1
    ring
  have h0 := shiftedPartition_le hL ν hβ (t • h)
  have h00 : (0 : Site d L → Spin N) = (0 : ℝ) • h := (zero_smul ℝ h).symm
  rw [h00, hZ, hZ] at h0
  have h1 := le_of_mul_le_mul_left h0 (exp_pos _)
  have e0 : ∫ φ, exp (-β * torusEnergy φ)
        * exp (β * 0 * gradientPairing h φ - β * 0 ^ 2 * bondSpread h / 2) ∂π₀
      = statePartitionFunction π₀ torusEnergy β := by
    refine integral_congr_ae (.of_forall fun φ => ?_)
    simp
  have et : ∫ φ, exp (-β * torusEnergy φ)
        * exp (β * t * gradientPairing h φ - β * t ^ 2 * bondSpread h / 2) ∂π₀
      = C * ∫ φ, exp (-β * torusEnergy φ) * exp (β * t * gradientPairing h φ) ∂π₀ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun φ => ?_)
    dsimp only
    rw [hC, mul_left_comm, ← exp_add (-β * t ^ 2 * bondSpread h / 2)]
    congr 2
    ring
  rw [e0, et] at h1
  have hpos := statePartitionFunction_pos (V := Site d L) (β := β) hν
    (continuous_torusEnergy (d := d) (L := L) (N := N))
  rw [← hπ] at hpos
  rw [torusMean, spinMean_eq_div, ← hπ, div_le_iff₀ hpos]
  have hC1 : exp (β * t ^ 2 * bondSpread h / 2) * C = 1 := by
    rw [hC, ← exp_add, ← exp_zero]
    congr 1
    ring
  have h2 := mul_le_mul_of_nonneg_left h1 (exp_pos (β * t ^ 2 * bondSpread h / 2)).le
  rwa [← mul_assoc, hC1, one_mul] at h2

/-- **The fluctuations of the gradient**: `⟨(∑ ∇φ · ∇h)²⟩ ≤ β⁻¹ ∑ ‖∇h‖²`. -/
theorem torusMean_sq_gradient_le (hL : Even L) (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (hβ : 0 < β)
    (h : Site d L → Spin N) :
    torusMean ν β (fun φ => gradientPairing h φ ^ 2) ≤ bondSpread h / β := by
  set A := gradientPairing h with hA
  set H := bondSpread h with hH
  set m := torusMean ν β fun φ => A φ ^ 2 with hm
  have hH0 : 0 ≤ H := bondSpread_nonneg h
  have hAc : Continuous A := continuous_gradientPairing h
  have hE := continuous_torusEnergy (d := d) (L := L) (N := N)
  -- the symmetrized bound
  have hsym : ∀ t : ℝ, 1 + β ^ 2 * t ^ 2 / 2 * m ≤ exp (β * t ^ 2 * H / 2) := by
    intro t
    have hcosh : ∀ y : ℝ, 2 + y ^ 2 ≤ exp y + exp (-y) := by
      intro y
      have h1 : (y / 2) ^ 2 ≤ sinh (y / 2) ^ 2 := by
        rw [sq_le_sq, abs_sinh]
        exact self_le_sinh_iff.2 (abs_nonneg _)
      have h2 : cosh y = 1 + 2 * sinh (y / 2) ^ 2 := by
        have h3 := cosh_two_mul (y / 2)
        rw [mul_div_cancel₀ y two_ne_zero, cosh_sq] at h3
        rw [h3]
        ring
      rw [cosh_eq] at h2
      linarith
    have h1 : torusMean ν β (fun φ => 2 + β ^ 2 * t ^ 2 * A φ ^ 2)
        ≤ torusMean ν β (fun φ => exp (β * t * A φ) + exp (β * (-t) * A φ)) := by
      refine spinMean_mono hν hE (by fun_prop) (by fun_prop) fun φ _ => ?_
      have := hcosh (β * t * A φ)
      rw [mul_pow, mul_pow] at this
      rwa [mul_neg, neg_mul]
    have h2 : torusMean ν β (fun φ => 2 + β ^ 2 * t ^ 2 * A φ ^ 2)
        = 2 + β ^ 2 * t ^ 2 * m := by
      rw [torusMean, spinMean_add hν hE (by fun_prop) (by fun_prop), spinMean_const hν hE,
        spinMean_const_mul, hm, torusMean]
    have h3 : torusMean ν β (fun φ => exp (β * t * A φ) + exp (β * (-t) * A φ))
        = torusMean ν β (fun φ => exp (β * t * A φ))
          + torusMean ν β (fun φ => exp (β * (-t) * A φ)) :=
      spinMean_add hν hE (by fun_prop) (by fun_prop)
    have h4 := torusMean_exp_gradient_le hL hν hβ.le h t
    have h5 := torusMean_exp_gradient_le hL hν hβ.le h (-t)
    rw [neg_sq] at h5
    rw [← hA, ← hH] at h4 h5
    rw [h2, h3] at h1
    linarith
  -- the limit `t → 0`
  have hlim : Tendsto (fun t : ℝ => β * H / 2 + β ^ 2 * H ^ 2 * t ^ 2 / 4) (𝓝[≠] 0)
      (𝓝 (β * H / 2)) := by
    have hc : Continuous fun t : ℝ => β * H / 2 + β ^ 2 * H ^ 2 * t ^ 2 / 4 := by fun_prop
    have := hc.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] 0, β ^ 2 / 2 * m ≤ β * H / 2 + β ^ 2 * H ^ 2 * t ^ 2 / 4 := by
    have hc : Continuous fun t : ℝ => β * t ^ 2 * H / 2 := by fun_prop
    have h0 : ∀ᶠ t : ℝ in 𝓝 0, β * t ^ 2 * H / 2 < 1 :=
      hc.tendsto 0 |>.eventually_lt_const (by simp)
    filter_upwards [nhdsWithin_le_nhds h0, self_mem_nhdsWithin] with t ht ht0
    have ht2 : 0 < t ^ 2 := by
      have : t ≠ 0 := ht0
      positivity
    set x := β * t ^ 2 * H / 2 with hx
    have hx0 : 0 ≤ x := by positivity
    have h1 := abs_exp_sub_one_sub_id_le (abs_le.2 ⟨by linarith, ht.le⟩ : |x| ≤ 1)
    have h2 := hsym t
    rw [← hx] at h2
    have h3 : β ^ 2 * t ^ 2 / 2 * m ≤ x + x ^ 2 := by
      linarith [(abs_le.1 h1).2]
    refine le_of_mul_le_mul_right ?_ ht2
    calc β ^ 2 / 2 * m * t ^ 2 = β ^ 2 * t ^ 2 / 2 * m := by ring
      _ ≤ x + x ^ 2 := h3
      _ = (β * H / 2 + β ^ 2 * H ^ 2 * t ^ 2 / 4) * t ^ 2 := by rw [hx]; ring
  have h1 := ge_of_tendsto hlim hsmall
  rw [le_div_iff₀ hβ]
  refine le_of_mul_le_mul_right ?_ hβ
  linear_combination 2 * h1

/-! ### Fourier transform -/

/-- The Fourier transform `φ̂(k) = L^{-d/2} ∑_x e^{-ik·x} φ_x` of the spins at the wave vector
`2πk/L`. -/
noncomputable def spinFourier (φ : Site d L → Spin N) (k : Site d L) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun j => ((√((L : ℝ) ^ d))⁻¹ : ℝ) * ∑ x, conj (planeWave k x) * (φ x j : ℂ)

theorem norm_sq_spinFourier (φ : Site d L → Spin N) (k : Site d L) :
    ‖spinFourier φ k‖ ^ 2
      = ((L : ℝ) ^ d)⁻¹ * ∑ j, ‖∑ x, conj (planeWave k x) * (φ x j : ℂ)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [spinFourier, PiLp.toLp_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, inv_pow, sq_sqrt (by positivity)]

theorem continuous_norm_sq_spinFourier (k : Site d L) :
    Continuous fun φ : Site d L → Spin N => ‖spinFourier φ k‖ ^ 2 := by
  simp only [norm_sq_spinFourier]
  refine continuous_const.mul (continuous_finsetSum _ fun j _ =>
    (continuous_finsetSum _ fun x _ => continuous_const.mul ?_).norm.pow 2)
  exact Complex.continuous_ofReal.comp
    ((PiLp.continuous_apply 2 _ j).comp (continuous_apply x))

/-- **Parseval's identity**: `∑_k ‖φ̂(k)‖² = ∑_x ‖φ_x‖²`. -/
theorem sum_norm_sq_spinFourier (φ : Site d L → Spin N) :
    ∑ k, ‖spinFourier φ k‖ ^ 2 = ∑ x, ‖φ x‖ ^ 2 := by
  have key : ∀ f : Site d L → ℝ, ∑ k, ‖∑ x, conj (planeWave k x) * (f x : ℂ)‖ ^ 2
      = (L : ℝ) ^ d * ∑ x, f x ^ 2 := by
    intro f
    have h : ∑ k, (∑ x, conj (planeWave k x) * (f x : ℂ))
          * conj (∑ x, conj (planeWave k x) * (f x : ℂ))
        = (L : ℂ) ^ d * ∑ x, (f x : ℂ) ^ 2 := by
      have horth : ∀ x y : Site d L, ∑ k, conj (planeWave k x) * planeWave k y
          = if x = y then (L : ℂ) ^ d else 0 := fun x y => by
        simp only [planeWave_comm _ x, planeWave_comm _ y, sum_conj_planeWave_mul]
      have e : ∀ k : Site d L, (∑ x, conj (planeWave k x) * (f x : ℂ))
            * conj (∑ x, conj (planeWave k x) * (f x : ℂ))
          = ∑ x, ∑ y, (conj (planeWave k x) * planeWave k y) * ((f x : ℂ) * f y) := by
        intro k
        rw [map_sum, sum_mul_sum]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        rw [map_mul, Complex.conj_conj, Complex.conj_ofReal]
        ring
      simp only [e]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      simp only [← sum_mul, horth, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, sq]
    simp only [Complex.mul_conj'] at h
    exact_mod_cast h
  have hN : (L : ℝ) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  simp only [norm_sq_spinFourier, ← mul_sum]
  rw [sum_comm]
  simp only [key]
  rw [← mul_sum, inv_mul_cancel_left₀ hN, sum_comm]
  exact sum_congr rfl fun x _ => (EuclideanSpace.real_norm_sq_eq _).symm

/-! ### The dispersion relation -/

omit [NeZero L] in
/-- `E(k) = ∑_i 4 sin² (π k_i / L) = 2 ∑_i (1 - cos (2π k_i / L))`. -/
theorem laplaceEigenvalue_eq_sum_cos (k : Site d L) :
    laplaceEigenvalue k = 2 * ∑ i, (1 - cos (2 * π * latticePoint k i)) := by
  rw [laplaceEigenvalue, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, cos_two_mul']
  linear_combination (2 : ℝ) * sin_sq_add_cos_sq (π * latticePoint k i)

/-- `E(k) > 0` for `k ≠ 0`. -/
theorem laplaceEigenvalue_pos {k : Site d L} (hk : k ≠ 0) : 0 < laplaceEigenvalue k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  refine sum_pos' (fun _ _ => by positivity) ⟨i, mem_univ _, ?_⟩
  have hmem := latticePoint_mem_unitCube k i (Set.mem_univ i)
  have h0 : 0 < latticePoint k i :=
    hmem.1.lt_of_ne' <| div_ne_zero
      (Nat.cast_ne_zero.2 fun h => hi ((ZMod.val_eq_zero _).1 h))
      (Nat.cast_ne_zero.2 (NeZero.ne L))
  have hs : 0 < sin (π * latticePoint k i) :=
    sin_pos_of_pos_of_lt_pi (mul_pos pi_pos h0)
      (mul_lt_of_lt_one_right pi_pos hmem.2)
  positivity

/-! ### The infrared bound -/

/-- A real eigenfunction `u` of the lattice Laplacian gives
`⟨(∑_x u_x φ_x^j)²⟩ ≤ ∑_x u_x² / (β E)`. -/
private theorem torusMean_sq_mode_le (hL : Even L) (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (hβ : 0 < β)
    {u : Site d L → ℝ} {E : ℝ} (hE : 0 < E)
    (hu : ∀ x, ∑ i, (2 * u x - u (x + step i) - u (x - step i)) = E * u x) (j : Fin N) :
    torusMean ν β (fun φ => (∑ x, u x * φ x j) ^ 2) ≤ (∑ x, u x ^ 2) / (β * E) := by
  set h : Site d L → Spin N := fun x => EuclideanSpace.single j (u x) with hh
  have hparts : ∀ w : Site d L → ℝ, ∑ b : Site d L × Fin d,
      (w b.1 - w (b.1 + step b.2)) * (u b.1 - u (b.1 + step b.2)) = E * ∑ x, u x * w x := by
    intro w
    rw [Fintype.sum_prod_type, sum_comm, mul_sum]
    have e : ∀ i : Fin d, ∑ x, (w x - w (x + step i)) * (u x - u (x + step i))
        = ∑ x, (2 * u x - u (x + step i) - u (x - step i)) * w x := fun i => by
      rw [← sum_step_mul_step]
      exact sum_congr rfl fun x _ => by ring
    simp only [e]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul, hu, mul_assoc]
  have hsub : ∀ a b : ℝ, (EuclideanSpace.single j a : Spin N) - EuclideanSpace.single j b
      = EuclideanSpace.single j (a - b) := fun a b => (PiLp.single_sub ..).symm
  have hA : ∀ φ : Site d L → Spin N, gradientPairing h φ = E * ∑ x, u x * φ x j := by
    intro φ
    rw [← hparts fun x => φ x j]
    refine sum_congr rfl fun b _ => ?_
    rw [hh]
    dsimp only
    rw [hsub, EuclideanSpace.inner_single_right, conj_trivial, mul_comm, PiLp.sub_apply]
  have hH : bondSpread h = E * ∑ x, u x ^ 2 := by
    have e : ∑ x, u x ^ 2 = ∑ x, u x * u x := by simp only [sq]
    rw [e, ← hparts u]
    refine sum_congr rfl fun b _ => ?_
    rw [hh]
    dsimp only
    rw [hsub, PiLp.norm_single, Real.norm_eq_abs, sq_abs, sq]
  have h1 := torusMean_sq_gradient_le hL hν hβ h
  simp only [hA, mul_pow] at h1
  rw [torusMean, spinMean_const_mul, hH, ← torusMean] at h1
  rw [le_div_iff₀ (mul_pos hβ hE)]
  rw [le_div_iff₀ hβ] at h1
  refine le_of_mul_le_mul_right ?_ hE
  linear_combination h1

/-- **The infrared bound**: `⟨‖φ̂(k)‖²⟩ ≤ N / (β E(k))` for `k ≠ 0`. -/
theorem torusMean_norm_sq_spinFourier_le (hL : Even L) (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (hβ : 0 < β)
    {k : Site d L} (hk : k ≠ 0) :
    torusMean ν β (fun φ => ‖spinFourier φ k‖ ^ 2) ≤ N / (β * laplaceEigenvalue k) := by
  set E := laplaceEigenvalue k with hEdef
  have hE : 0 < E := laplaceEigenvalue_pos hk
  set c : Site d L → ℝ := fun x => (planeWave k x).re with hc
  set s : Site d L → ℝ := fun x => (planeWave k x).im with hs
  have hcE : ∀ x, ∑ i, (2 * c x - c (x + step i) - c (x - step i)) = E * c x := fun x => by
    have h := congrArg Complex.re (planeWave_laplacian k x)
    rw [Complex.re_sum, Complex.re_ofReal_mul] at h
    simpa [hc] using h
  have hsE : ∀ x, ∑ i, (2 * s x - s (x + step i) - s (x - step i)) = E * s x := fun x => by
    have h := congrArg Complex.im (planeWave_laplacian k x)
    rw [Complex.im_sum, Complex.im_ofReal_mul] at h
    simpa [hs] using h
  have hsplit : ∀ (φ : Site d L → Spin N) (j : Fin N),
      ‖∑ x, conj (planeWave k x) * (φ x j : ℂ)‖ ^ 2
        = (∑ x, c x * φ x j) ^ 2 + (∑ x, s x * φ x j) ^ 2 := by
    intro φ j
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum, sq, sq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add, neg_mul,
      sum_neg_distrib, hc, hs]
    ring
  have hE0 := continuous_torusEnergy (d := d) (L := L) (N := N)
  have hcont : ∀ (u : Site d L → ℝ) (j : Fin N),
      Continuous fun φ : Site d L → Spin N => (∑ x, u x * φ x j) ^ 2 := fun u j =>
    (continuous_finsetSum _ fun x _ => continuous_const.mul
      ((PiLp.continuous_apply 2 _ j).comp (continuous_apply x))).pow 2
  have hmean : torusMean ν β (fun φ => ‖spinFourier φ k‖ ^ 2)
      = ((L : ℝ) ^ d)⁻¹ * ∑ j, (torusMean ν β (fun φ => (∑ x, c x * φ x j) ^ 2)
        + torusMean ν β (fun φ => (∑ x, s x * φ x j) ^ 2)) := by
    simp only [norm_sq_spinFourier, hsplit, torusMean]
    rw [spinMean_const_mul, spinMean_sum (F := fun j (φ : Site d L → Spin N) =>
      (∑ x, c x * φ x j) ^ 2 + (∑ x, s x * φ x j) ^ 2) univ hν hE0
      fun j => (hcont c j).add (hcont s j)]
    exact congrArg _ (sum_congr rfl fun j _ => spinMean_add hν hE0 (hcont c j) (hcont s j))
  have hsum : ∑ x, c x ^ 2 + ∑ x, s x ^ 2 = (L : ℝ) ^ d := by
    have h1 : ∀ x, c x ^ 2 + s x ^ 2 = 1 := fun x => by
      have h : Complex.normSq (planeWave k x) = 1 := by
        rw [← Complex.sq_norm, planeWave, ZMod.stdAddChar_apply, Circle.norm_coe, one_pow]
      rwa [Complex.normSq_apply, ← sq, ← sq] at h
    rw [← sum_add_distrib]
    simp only [h1, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_pow]
  have hN : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) d
  have hj : ∀ j : Fin N, torusMean ν β (fun φ => (∑ x, c x * φ x j) ^ 2)
      + torusMean ν β (fun φ => (∑ x, s x * φ x j) ^ 2) ≤ (L : ℝ) ^ d / (β * E) := fun j => by
    refine (add_le_add (torusMean_sq_mode_le hL hν hβ hE hcE j)
      (torusMean_sq_mode_le hL hν hβ hE hsE j)).trans_eq ?_
    rw [← add_div, hsum]
  rw [hmean]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hj j)
    (inv_nonneg.2 hN.le)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm, ← mul_div_assoc,
    inv_mul_cancel₀ hN.ne', mul_one_div]

end PhysicsMath.StatisticalMechanics.VectorSpins
