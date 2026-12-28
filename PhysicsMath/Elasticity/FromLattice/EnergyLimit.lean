module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Elasticity.FromLattice.Convergence
public import PhysicsMath.Mathematics.RiemannSum

/-!
# The energy of the lattice converges to the elastic energy

## Physical assumptions
- None beyond the description of the lattice.

## Main definitions
- `elasticEnergy`: `∫ (ρ/2 |∂_t U|² + W(∇U))` over the unit cube

## Main results
- `strainEnergyDensity_eq`: `W = ½ ∑ C_ijkl ∂_j u_i ∂_l u_k`
- `tendsto_latticeEnergy_sample`: the lattice energy of a periodic `C¹` field tends to its elastic
  energy
- `tendsto_latticeEnergy_solution`: the energy of the lattice solutions tends to the elastic energy
  of the continuum solution

## References
- M. Born, K. Huang, *Dynamical Theory of Crystal Lattices*
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped ContDiff Topology

namespace PhysicsMath.Elasticity.FromLattice

variable {d : ℕ} {β : Type*} [Fintype β] (S : Springs d β) (n : β → Fin d → ℤ)

/-- The density `W = ¼ ∑ (κ/|r|²) (r·∇ (r·f))²` of the strain energy of the continuum limit. -/
noncomputable def strainEnergyDensity (f : (Fin d → ℝ) → Fin d → ℝ) (y : Fin d → ℝ) : ℝ :=
  1 / 4 * ∑ b, S.coefficient b
    * fderiv ℝ (fun z => ∑ j, S.bond b j * f z j) y (S.bond b) ^ 2

/-- The energy of the elastic continuum in the unit cube: kinetic and strain energy. -/
noncomputable def elasticEnergy (ρ : ℝ) (f g : (Fin d → ℝ) → Fin d → ℝ) : ℝ :=
  ∫ y in Icc (0 : Fin d → ℝ) 1, (ρ / 2 * ∑ i, g y i ^ 2 + strainEnergyDensity S f y)

/-- The strain energy is `½ ∑ C_ijkl ∂_j f_i ∂_l f_k`. -/
theorem strainEnergyDensity_eq {f : (Fin d → ℝ) → Fin d → ℝ} (hf : ContDiff ℝ 1 f)
    (y : Fin d → ℝ) :
    strainEnergyDensity S f y
      = 1 / 2 * ∑ i, ∑ j, ∑ k, ∑ l, S.elasticTensor i j k l
          * partialDeriv j (fun z => f z i) y * partialDeriv l (fun z => f z k) y := by
  have hfi : ∀ i, DifferentiableAt ℝ (fun z => f z i) y := fun i =>
    (contDiff_pi.1 hf i).differentiable one_ne_zero y
  have h : ∀ b, fderiv ℝ (fun z => ∑ j, S.bond b j * f z j) y (S.bond b)
      = ∑ i, ∑ j, S.bond b i * S.bond b j * partialDeriv j (fun z => f z i) y := by
    intro b
    rw [fderiv_fun_sum fun i _ => (hfi i).const_mul (S.bond b i), _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_const_mul (hfi i), _root_.smul_apply, fderiv_apply_eq_sum]
    simp only [smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have sq : ∀ b, S.coefficient b
        * fderiv ℝ (fun z => ∑ j, S.bond b j * f z j) y (S.bond b) ^ 2
      = ∑ i, ∑ j, ∑ k, ∑ l, S.coefficient b * (S.bond b i * S.bond b j * S.bond b k * S.bond b l)
          * partialDeriv j (fun z => f z i) y * partialDeriv l (fun z => f z k) y := by
    intro b
    rw [h, pow_two]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have half : ∀ i j k l, S.elasticTensor i j k l
      = (∑ b, S.coefficient b * (S.bond b i * S.bond b j * S.bond b k * S.bond b l)) / 2 := by
    intro i j k l
    rw [Springs.elasticTensor, Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ => by ring
  have swap : ∀ F : β → Fin d → Fin d → Fin d → Fin d → ℝ,
      ∑ b, ∑ i, ∑ j, ∑ k, ∑ l, F b i j k l = ∑ i, ∑ j, ∑ k, ∑ l, ∑ b, F b i j k l := fun F => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  have R : ∑ i, ∑ j, ∑ k, ∑ l, S.elasticTensor i j k l * partialDeriv j (fun z => f z i) y
        * partialDeriv l (fun z => f z k) y
      = (∑ b, S.coefficient b
          * fderiv ℝ (fun z => ∑ j, S.bond b j * f z j) y (S.bond b) ^ 2) / 2 := by
    simp only [sq, swap, half, Finset.sum_div, Finset.sum_mul, div_mul_eq_mul_div]
  rw [strainEnergyDensity, R]
  ring

/-- The lattice energy of the values of a periodic field at the sites tends to the elastic
energy. -/
theorem tendsto_latticeEnergy_sample (hn : ∀ b j, S.bond b j = n b j) (ρ : ℝ)
    {f g : (Fin d → ℝ) → Fin d → ℝ} (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hfp : IsPeriodic f) :
    Tendsto (fun N : ℕ => if h : N = 0 then 0 else
        haveI : NeZero N := ⟨h⟩
        latticeEnergy S n ρ (fun x : Site d N => f (position x)) fun x => g (position x))
      atTop (𝓝 (elasticEnergy S ρ f g)) := by
  set F : β → (Fin d → ℝ) → ℝ := fun b z => ∑ j, S.bond b j * f z j with hF
  have hFc : ∀ b, ContDiff ℝ 1 (F b) := fun b =>
    ContDiff.sum fun j _ => contDiff_const.mul (contDiff_pi.1 hf j)
  -- the difference quotient as an average of the derivative
  set G : β → ℝ × (Fin d → ℝ) → ℝ := fun b q =>
    ∫ τ in (0 : ℝ)..1, fderiv ℝ (F b) (q.2 + (τ * q.1) • S.bond b) (S.bond b) with hG
  have hGc : ∀ b, Continuous (G b) := by
    intro b
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    have hd := (hFc b).continuous_fderiv one_ne_zero
    exact (hd.comp ((continuous_snd.comp continuous_fst).add
      ((continuous_snd.mul (continuous_fst.comp continuous_fst)).smul continuous_const))).clm_apply
      continuous_const
  have hquot : ∀ b (a : ℝ) (y : Fin d → ℝ),
      F b (y + a • S.bond b) - F b y = a * G b (a, y) := by
    intro b a y
    have hline : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => y + (τ * a) • S.bond b) (a • S.bond b) τ := by
      intro τ
      simpa using (((hasDerivAt_id τ).mul_const a).smul_const (S.bond b)).const_add y
    have hd : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => F b (y + (τ * a) • S.bond b))
        (a * fderiv ℝ (F b) (y + (τ * a) • S.bond b) (S.bond b)) τ := by
      intro τ
      have h := ((hFc b).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt τ (hline τ)
      rw [map_smul, smul_eq_mul] at h
      exact h
    have hcont : Continuous fun τ : ℝ =>
        a * fderiv ℝ (F b) (y + (τ * a) • S.bond b) (S.bond b) := by
      have hc := (hFc b).continuous_fderiv one_ne_zero
      exact continuous_const.mul ((hc.comp (continuous_const.add
        ((continuous_id.mul continuous_const).smul continuous_const))).clm_apply continuous_const)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hd τ)
      (hcont.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul] at h
    simpa [hG] using h.symm
  set Φ : ℝ × (Fin d → ℝ) → ℝ := fun q =>
    ρ / 2 * ∑ i, g q.2 i ^ 2 + 1 / 4 * ∑ b, S.coefficient b * G b q ^ 2 with hΦ
  have hΦc : Continuous Φ := by
    refine (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (hg.comp continuous_snd)).pow 2)).add
      (continuous_const.mul (continuous_finsetSum _ fun b _ =>
        continuous_const.mul ((hGc b).pow 2)))
  have hlim : ∫ y in Icc (0 : Fin d → ℝ) 1, Φ (0, y) = elasticEnergy S ρ f g := by
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    simp [hΦ, hG, hF, strainEnergyDensity]
  rw [← hlim]
  refine (tendsto_cubeRiemannSum_family hΦc).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : NeZero N := ⟨hN.ne'⟩
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [dite_eq_right hN.ne', latticeEnergy]
  congr 1
  refine (sum_zmod_eq_sum_fin (N := N) fun x => Φ (1 / N, fun j => (x j : ℝ) / N)).symm.trans
    (Finset.sum_congr rfl fun x _ => ?_)
  have hstretch : ∀ b, stretch S n (fun x : Site d N => f (position x)) b x
      = 1 / N * G b (1 / N, position x) := by
    intro b
    have e : (fun j => (n b j : ℝ)) = S.bond b := funext fun j => (hn b j).symm
    rw [← hquot]
    simp only [stretch, hfp.apply_position_shift, e, hF, mul_sub, Finset.sum_sub_distrib]
  change Φ (1 / N, position x) = _
  simp only [hΦ, hstretch, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  field_simp

/-! ### The energy norm of the error -/

variable {S n}

/-- The square root of the lattice energy satisfies the triangle inequality. -/
theorem abs_sqrt_latticeEnergy_sub_le {N : ℕ} [NeZero N] (hκ : ∀ b, 0 ≤ S.stiffness b) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (u v u' v' : Site d N → Fin d → ℝ) :
    |√(latticeEnergy S n ρ u v) - √(latticeEnergy S n ρ u' v')|
      ≤ √(latticeEnergy S n ρ (u - u') (v - v')) := by
  have hNd : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (NeZero.pos N)) d
  -- the energy is the square of the length of this vector
  set z : (Site d N → Fin d → ℝ) → (Site d N → Fin d → ℝ)
      → EuclideanSpace ℝ ((Site d N × Fin d) ⊕ (Site d N × β)) := fun u v =>
    WithLp.toLp 2 (Sum.elim (fun p => √(ρ / 2 / (N : ℝ) ^ d) * v p.1 p.2)
      fun p => √((N : ℝ) ^ 2 / 4 * S.coefficient p.2 / (N : ℝ) ^ d) * stretch S n u p.2 p.1)
    with hz
  have h : ∀ u v, √(latticeEnergy S n ρ u v) = ‖z u v‖ := by
    intro u v
    rw [EuclideanSpace.norm_eq]
    congr 1
    have h1 : 0 ≤ ρ / 2 / (N : ℝ) ^ d := by positivity
    have h2 : ∀ b, 0 ≤ (N : ℝ) ^ 2 / 4 * S.coefficient b / (N : ℝ) ^ d := fun b => by
      have := coefficient_nonneg hκ b
      positivity
    simp only [hz, Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      mul_pow, Real.sq_sqrt h1, Real.sq_sqrt (h2 _), Fintype.sum_prod_type, latticeEnergy,
      Finset.sum_add_distrib, add_div, Finset.sum_div, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => by ring
  have hsub : z (u - u') (v - v') = z u v - z u' v' := by
    refine PiLp.ext fun p => ?_
    rcases p with p | p
    · simp [hz, mul_sub]
    · simp [hz, stretch_sub, mul_sub]
  rw [h, h, h, hsub]
  exact abs_norm_sub_norm_le _ _

/-- **Convergence of the energy**: the energy of the lattice solutions that start from the values of
a periodic `C⁴` solution of the continuum equation tends to the elastic energy of that solution. -/
theorem tendsto_latticeEnergy_solution (hn : ∀ b j, S.bond b j = n b j)
    (hκ : ∀ b, 0 ≤ S.stiffness b) {ρ : ℝ} (hρ : 0 < ρ) {U : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    (hU : IsContinuumSolution S ρ U)
    (u v : (N : ℕ) → ℝ → Site d N → Fin d → ℝ)
    (hu : ∀ N, N ≠ 0 → IsLatticeMotion S n ρ (u N) (v N))
    (h0 : ∀ N, N ≠ 0 → u N 0 = sample U 0) (h0' : ∀ N, N ≠ 0 → v N 0 = sampleVelocity U 0)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ => if h : N = 0 then 0 else
        haveI : NeZero N := ⟨h⟩
        latticeEnergy S n ρ (u N t) (v N t))
      atTop (𝓝 (elasticEnergy S ρ (U t) fun y i => deriv (fun s => U s y i) t)) := by
  have hf : ContDiff ℝ 1 (U t) := (hU.contDiff_space t).of_le (by norm_num)
  have hg : Continuous fun (y : Fin d → ℝ) i => deriv (fun s => U s y i) t := by
    refine continuous_pi fun i => ?_
    have hc : ContDiff ℝ 4 fun p : ℝ × (Fin d → ℝ) => U p.1 p.2 i := contDiff_pi.1 hU.contDiff i
    have e : (fun y => deriv (fun s => U s y i) t)
        = fun y => fderiv ℝ (fun p : ℝ × (Fin d → ℝ) => U p.1 p.2 i) (t, y) (1, 0) := by
      funext y
      have h1 := (hc.differentiable (by norm_num) (t, y)).hasFDerivAt
      have h2 : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : Fin d → ℝ)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
      exact (h1.comp_hasDerivAt t h2).deriv
    rw [e]
    exact ((hc.continuous_fderiv (by norm_num)).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have hsample := tendsto_latticeEnergy_sample S n hn ρ hf hg (hU.periodic t)
  obtain ⟨C, hC⟩ := exists_bound_error hn hκ hρ hU t
  have herr : Tendsto (fun N : ℕ => C * (1 / (N : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat.pow 2).const_mul C
  have hsqrt : Tendsto (fun N : ℕ => √(if h : N = 0 then 0 else
        haveI : NeZero N := ⟨h⟩
        latticeEnergy S n ρ (u N t) (v N t))) atTop
      (𝓝 (√(elasticEnergy S ρ (U t) fun y i => deriv (fun s => U s y i) t))) := by
    refine hsample.sqrt.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      ?_ herr)
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : NeZero N := ⟨hN.ne'⟩
    rw [dite_eq_right hN.ne', dite_eq_right hN.ne', dist_comm, Real.dist_eq]
    exact (abs_sqrt_latticeEnergy_sub_le hκ hρ.le _ _ _ _).trans
      (hC N (u N) (v N) (hu N hN.ne') (h0 N hN.ne') (h0' N hN.ne') t ⟨ht, le_rfl⟩)
  have henergy : ∀ (N : ℕ) [NeZero N] (a b : Site d N → Fin d → ℝ),
      0 ≤ latticeEnergy S n ρ a b := by
    intro N _ a b
    refine div_nonneg (Finset.sum_nonneg fun x _ => add_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ =>
        mul_nonneg (coefficient_nonneg hκ b) (sq_nonneg _)))) (by positivity)
  have hlim0 : 0 ≤ elasticEnergy S ρ (U t) fun y i => deriv (fun s => U s y i) t :=
    setIntegral_nonneg measurableSet_Icc fun y _ => add_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ =>
        mul_nonneg (coefficient_nonneg hκ b) (sq_nonneg _)))
  have h := hsqrt.pow 2
  rw [Real.sq_sqrt hlim0] at h
  refine h.congr fun N => Real.sq_sqrt ?_
  split
  · exact le_rfl
  · have : NeZero N := ⟨‹¬N = 0›⟩
    exact henergy N _ _

end PhysicsMath.Elasticity.FromLattice
