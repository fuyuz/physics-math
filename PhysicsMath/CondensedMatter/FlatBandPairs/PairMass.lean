module

public import PhysicsMath.CondensedMatter.BandGeometry.QuantumMetric
public import PhysicsMath.CondensedMatter.FlatBandPairs.PairDispersion

/-!
# The mass of a pair in a flat band and the quantum metric

The band `P(k)` is now given on the whole momentum plane and sampled at finitely many momenta
`k s`, and the pair of total momentum `q` has the matrix `h(q)` with `A s = P(k s + q)` and
`B s = P(k s)`. For a crystal the `k s` are its momenta and `q` is one of their differences; the
statements hold for every `q` of the plane. With the uniform vector as a trial state,

`E(q) - E(0) ≤ (U/n) · mean (r - tr (P(k) P(k+q))) = (U/n) ∑ ḡ_ij q_i q_j + o(|q|²)`,

where `n` is the number of orbitals and `ḡ` the mean of the quantum metric. So the inverse mass of
the pair is at most `(2U/n) ḡ` (Törmä, Liang, Peotta). It is equal to it if the uniform vector
stays an eigenvector of `h(q)`, which holds if the orbitals are equivalent by a symmetry, and if
the orbitals are linked by the band. So **electrons whose own mass is infinite form pairs of a
finite mass**, as far as the metric does not vanish.

## Physical assumptions
Those of `PairDispersion.lean`, with the spin-down band `conj P(-k)`; equal filling of the
orbitals at the sampled momenta.

## Main definitions
- `pairSample P k q`: the matrix `h(q)`
- `meanMetric P k`: the mean of the quantum metric over the sampled momenta

## Main results
- `pairSample_energy_sub_le`: the bound by the trial state
- `isLittleO_mean_distance`: its expansion is the metric
- `eventually_energy_sub_le`, `inverseMass_le`: **the inverse mass is at most `(2U/n) ḡ`**
- `isLittleO_energy_of_symmetric`: **the case of equality**

## References
- P. Törmä, L. Liang, S. Peotta, *Quantum metric and effective mass of a two-body bound state in a
  flat band*, Phys. Rev. B **98**, 220511 (2018)
- S. Peotta, P. Törmä, *Superfluidity in topologically nontrivial flat bands*, Nat. Commun. **6**,
  8944 (2015)
- P. Törmä, S. Peotta, B. A. Bernevig, *Superconductivity, superfluidity and quantum geometry in
  twisted multilayer systems*, Nat. Rev. Phys. **4**, 528 (2022)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.FlatBandPairs

open Matrix Finset Filter Asymptotics
open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.BandGeometry
open PhysicsMath.CondensedMatter.ChernInsulators
open scoped Topology ComplexConjugate ComplexOrder

variable {ι α : Type*} [Fintype ι] [Fintype α] {P : ℝ × ℝ → Matrix α α ℂ} {k : ι → ℝ × ℝ}
  {ν U : ℝ} {E : ℝ × ℝ → ℝ}

/-- The matrix `h(q)` of a pair of total momentum `q`, for the band sampled at the momenta
`k s`. -/
noncomputable def pairSample (P : ℝ × ℝ → Matrix α α ℂ) (k : ι → ℝ × ℝ) (q : ℝ × ℝ) :
    Matrix α α ℂ :=
  pairMatrix (fun s => P (k s + q)) fun s => P (k s)

/-- The mean of the quantum metric over the sampled momenta. -/
noncomputable def meanMetric (P : ℝ × ℝ → Matrix α α ℂ) (k : ι → ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ s, quantumMetric P (k s)

/-- The mean of `r - tr (P(k) P(k+q))`, the distance of the states at `k` and `k + q`. -/
noncomputable def meanDistance (P : ℝ × ℝ → Matrix α α ℂ) (k : ι → ℝ × ℝ) (q : ℝ × ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ s, ((P (k s)).trace - (P (k s) * P (k s + q)).trace).re

private theorem isStarProjection_band (hP : IsBand P) (x : ℝ × ℝ) : IsStarProjection (P x) :=
  ⟨hP.idem x, hP.isHermitian x⟩

/-- The row sums of `h(q)` are the mean of the diagonal of `P(k+q) P(k)`. -/
private theorem pairSample_mulVec_one (hP : IsBand P) (q : ℝ × ℝ) (a : α) :
    (pairSample P k q *ᵥ 1) a
      = (Fintype.card ι : ℂ)⁻¹ * ∑ s, (P (k s + q) * P (k s)) a a := by
  simp only [pairSample, pairMatrix, mulVec, dotProduct, of_apply, Pi.one_apply, mul_one,
    Matrix.mul_apply]
  rw [← mul_sum, sum_comm]
  refine congrArg _ (sum_congr rfl fun s _ => sum_congr rfl fun b _ => ?_)
  rw [← (hP.isHermitian (k s)).apply b a, starRingEnd_apply]

/-- The value of `h(q)` on the uniform vector. -/
private theorem quadForm_pairSample_one (hP : IsBand P) (q : ℝ × ℝ) :
    quadForm (pairSample P k q) 1
      = (Fintype.card ι : ℝ)⁻¹ * ∑ s, ((P (k s) * P (k s + q)).trace).re := by
  have e : star (1 : α → ℂ) ⬝ᵥ (pairSample P k q *ᵥ 1)
      = ((Fintype.card ι : ℝ)⁻¹ : ℝ) * ∑ s, (P (k s) * P (k s + q)).trace := by
    simp only [dotProduct, Pi.star_apply, Pi.one_apply, star_one, one_mul,
      pairSample_mulVec_one hP, ← mul_sum, Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [sum_comm]
    refine congrArg _ (sum_congr rfl fun s _ => ?_)
    rw [trace_mul_comm]
    rfl
  rw [quadForm, e, Complex.re_ofReal_mul, Complex.re_sum]

private theorem sqNorm_one : sqNorm (1 : α → ℂ) = Fintype.card α := by
  simp [sqNorm_eq_sum]

private theorem mean_trace (hf : HasFilling (fun s => P (k s)) ν) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ s, (P (k s)).trace.re = Fintype.card α * ν := by
  have h : ∀ a, (Fintype.card ι : ℝ)⁻¹ * ∑ s, (P (k s) a a).re = ν := by
    intro a
    have := congrArg Complex.re (hf a)
    rwa [show (Fintype.card ι : ℂ)⁻¹ = (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_sum, Complex.ofReal_re] at this
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  rw [sum_comm, mul_sum, sum_congr rfl fun a _ => h a, sum_const, card_univ, nsmul_eq_mul]

private theorem form_neg_smul (M : Matrix α α ℂ) (w : α → ℂ) :
    quadForm (-(U : ℂ) • M) w = -U * quadForm M w := by
  rw [quadForm, quadForm, smul_mulVec, dotProduct_smul, smul_eq_mul, ← Complex.ofReal_neg,
    Complex.re_ofReal_mul]

/-- **The uniform vector as a trial state**: `E(q) - (-U ν) ≤ (U/n) · mean distance`. -/
theorem pairSample_energy_sub_le [Nonempty α] (hP : IsBand P)
    (hf : HasFilling (fun s => P (k s)) ν) {q : ℝ × ℝ} {Eq : ℝ}
    (h : IsLeastEnergy (-(U : ℂ) • pairSample P k q) (fun _ => True) Eq) :
    Eq - -(U * ν) ≤ U / Fintype.card α * meanDistance P k q := by
  have n0 : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have t := h.le_quadForm 1 fun _ hi => absurd trivial hi
  rw [form_neg_smul, sqNorm_one, quadForm_pairSample_one hP] at t
  have d : meanDistance P k q = Fintype.card α * ν
      - (Fintype.card ι : ℝ)⁻¹ * ∑ s, ((P (k s) * P (k s + q)).trace).re := by
    simp only [meanDistance, Complex.sub_re, sum_sub_distrib, mul_sub, mean_trace hf]
  rw [d, div_mul_eq_mul_div, le_div_iff₀ n0]
  linear_combination t

/-- At `q = 0` the energy of the pair is `-U ν`. -/
theorem pairSample_energy_zero [Nonempty α] (hP : IsBand P)
    (hf : HasFilling (fun s => P (k s)) ν) (hU : 0 ≤ U) {E₀ : ℝ}
    (h : IsLeastEnergy (-(U : ℂ) • pairSample P k 0) (fun _ => True) E₀) : E₀ = -(U * ν) := by
  have proj : ∀ s : ι, IsStarProjection (P (k s)) := fun s => isStarProjection_band hP _
  refine le_antisymm ?_ ?_
  · have t := pairSample_energy_sub_le hP hf h
    have z : meanDistance P k 0 = 0 := by
      simp only [meanDistance, add_zero, hP.idem, sub_self, Complex.zero_re, sum_const_zero,
        mul_zero]
    rw [z, mul_zero] at t
    linarith
  · obtain ⟨v, hv, -, hvE⟩ := h.exists_eigenvector
    have e := quadForm_of_mulVec_eq hvE
    rw [form_neg_smul] at e
    have zero : pairSample P k 0 = pairMatrix (fun s => P (k s)) fun s => P (k s) := by
      simp only [pairSample, add_zero]
    have le := mul_le_mul_of_nonneg_left (quadForm_pairMatrix_le proj proj hf hf v) hU
    rw [zero] at e
    exact le_of_mul_le_mul_right (by linarith) (sqNorm_pos hv)

/-- **The expansion of the mean distance is the mean metric.** -/
theorem isLittleO_mean_distance (hP : IsBand P) :
    (fun q : ℝ × ℝ => meanDistance P k q - ![q.1, q.2] ⬝ᵥ meanMetric P k *ᵥ ![q.1, q.2])
      =o[𝓝 0] fun q => ‖q‖ ^ 2 := by
  have h : ∀ s, (fun q : ℝ × ℝ => ((P (k s)).trace - (P (k s) * P (k s + q)).trace).re
      - ![q.1, q.2] ⬝ᵥ quantumMetric P (k s) *ᵥ ![q.1, q.2]) =o[𝓝 0] fun q => ‖q‖ ^ 2 := fun s =>
    isLittleO_distance (fun a b => (hP.smooth (k s)).differentiableAt two_ne_zero a b) hP.idem
      fun q => hP.toIsPeriodicIdempotent.trace_eq _ _
  have e : (fun q : ℝ × ℝ => meanDistance P k q - ![q.1, q.2] ⬝ᵥ meanMetric P k *ᵥ ![q.1, q.2])
      = fun q => (Fintype.card ι : ℝ)⁻¹ * ∑ s,
        (((P (k s)).trace - (P (k s) * P (k s + q)).trace).re
          - ![q.1, q.2] ⬝ᵥ quantumMetric P (k s) *ᵥ ![q.1, q.2]) := by
    funext q
    simp only [meanDistance, meanMetric, smul_mulVec, dotProduct_smul, smul_eq_mul, sum_mulVec,
      dotProduct_sum, sum_sub_distrib, mul_sub]
  rw [e]
  exact (IsLittleO.fun_sum fun s _ => h s).const_mul_left _

/-- `E(q) - E(0) ≤ (U/n) q ḡ q + ε |q|²` for small `q`. -/
theorem eventually_energy_sub_le [Nonempty α] (hP : IsBand P)
    (hf : HasFilling (fun s => P (k s)) ν) (hU : 0 ≤ U)
    (h : ∀ q, IsLeastEnergy (-(U : ℂ) • pairSample P k q) (fun _ => True) (E q))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), E q - E 0
      ≤ U / Fintype.card α * (![q.1, q.2] ⬝ᵥ meanMetric P k *ᵥ ![q.1, q.2]) + ε * ‖q‖ ^ 2 := by
  have c : 0 ≤ U / Fintype.card α := by positivity
  have o := ((isLittleO_mean_distance (k := k) hP).const_mul_left
    (U / Fintype.card α)).def hε
  filter_upwards [o] with q hq
  have t := pairSample_energy_sub_le hP hf (h q)
  rw [Real.norm_of_nonneg (sq_nonneg ‖q‖)] at hq
  have := (le_abs_self _).trans hq
  rw [pairSample_energy_zero hP hf hU (h 0)]
  linear_combination t + this

/-- **The inverse mass of the pair is at most `(2U/n) ḡ`**: if the energy of the pair is
`E(q) = E(0) + ½ q M q + o(|q|²)` with a symmetric matrix `M`, then `(2U/n) ḡ - M` is positive
semidefinite. -/
theorem inverseMass_le [Nonempty α] (hP : IsBand P) (hf : HasFilling (fun s => P (k s)) ν)
    (hU : 0 ≤ U) (h : ∀ q, IsLeastEnergy (-(U : ℂ) • pairSample P k q) (fun _ => True) (E q))
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHermitian)
    (hE : (fun q : ℝ × ℝ => E q - E 0 - (![q.1, q.2] ⬝ᵥ M *ᵥ ![q.1, q.2]) / 2)
      =o[𝓝 0] fun q => ‖q‖ ^ 2) :
    ((2 * U / Fintype.card α) • meanMetric P k - M).PosSemidef := by
  have hg : (meanMetric P k).IsHermitian := by
    refine IsHermitian.smul ?_ (IsSelfAdjoint.all _)
    refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [Matrix.sum_apply, star_trivial]
    exact sum_congr rfl fun s _ => by
      simpa only [star_trivial] using (quantumMetric_isHermitian P (k s)).apply i j
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((hg.smul (IsSelfAdjoint.all _)).sub hM) fun v => ?_
  set w : ℝ × ℝ := (v 0, v 1) with hw
  have hv : v = ![w.1, w.2] := by
    ext i
    fin_cases i <;> rfl
  set G := v ⬝ᵥ meanMetric P k *ᵥ v with hG
  set Q := v ⬝ᵥ M *ᵥ v with hQ
  have key : ∀ ε > 0, Q / 2 ≤ U / Fintype.card α * G + ε * (2 * ‖w‖ ^ 2) := by
    intro ε hε
    have t : Tendsto (fun t : ℝ => t • w) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => t • w := continuous_id.smul continuous_const
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have both := t.eventually ((eventually_energy_sub_le hP hf hU h hε).and (hE.def hε))
    obtain ⟨s, ⟨h1, h2⟩, hs⟩ := (both.and self_mem_nhdsWithin).exists
    have hs0 : (0 : ℝ) < s := hs
    have sq : ∀ N : Matrix (Fin 2) (Fin 2) ℝ,
        ![(s • w).1, (s • w).2] ⬝ᵥ N *ᵥ ![(s • w).1, (s • w).2]
          = s ^ 2 * (v ⬝ᵥ N *ᵥ v) := by
      intro N
      have : ![(s • w).1, (s • w).2] = s • v := by
        rw [hv]
        ext i
        fin_cases i <;> rfl
      rw [this, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sq,
        mul_assoc]
    rw [sq, norm_smul, Real.norm_of_nonneg hs0.le] at h1
    rw [sq, norm_smul, Real.norm_of_nonneg hs0.le, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_eq_abs] at h2
    rw [← hG] at h1
    rw [← hQ] at h2
    have h3 := (neg_le_abs _).trans h2
    refine le_of_mul_le_mul_left ?_ (pow_pos hs0 2)
    linear_combination h1 + h3
  have main : Q / 2 ≤ U / Fintype.card α * G := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have d : 0 < 2 * ‖w‖ ^ 2 + 1 := by positivity
    refine (key (ε / (2 * ‖w‖ ^ 2 + 1)) (div_pos hε d)).trans (add_le_add le_rfl ?_)
    rw [div_mul_eq_mul_div, div_le_iff₀ d]
    nlinarith
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← hG, ← hQ, mul_div_assoc, mul_assoc]
  linarith

/-- **The case of equality**: if the uniform vector stays an eigenvector of `h(q)`, that is, the
mean of the diagonal of `P(k+q) P(k)` is the same for all orbitals, and the orbitals are linked by
the band, then `E(q) - E(0) = (U/n) q ḡ q + o(|q|²)`: the inverse mass of the pair is
`(2U/n) ḡ`. -/
theorem isLittleO_energy_of_symmetric [Nonempty α] [Nonempty ι] (hP : IsBand P)
    (hf : HasFilling (fun s => P (k s)) ν) (hU : 0 ≤ U)
    (h : ∀ q, IsLeastEnergy (-(U : ℂ) • pairSample P k q) (fun _ => True) (E q))
    (hsym : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), ∀ a b, ∑ s, (P (k s + q) * P (k s)) a a
      = ∑ s, (P (k s + q) * P (k s)) b b)
    (hlink : IsLinked fun s => P (k s)) :
    (fun q : ℝ × ℝ => E q - E 0
      - U / Fintype.card α * (![q.1, q.2] ⬝ᵥ meanMetric P k *ᵥ ![q.1, q.2]))
      =o[𝓝 0] fun q => ‖q‖ ^ 2 := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have n0 : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a₀⟩)
  set lam : ℝ × ℝ → ℝ := fun q => quadForm (pairSample P k q) 1 / Fintype.card α with hlam
  have proj : ∀ s : ι, IsStarProjection (P (k s)) := fun s => isStarProjection_band hP _
  have heig : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), pairSample P k q *ᵥ 1 = (lam q : ℂ) • 1 := by
    filter_upwards [hsym] with q hq
    set c := (pairSample P k q *ᵥ 1) a₀ with hc
    have all : pairSample P k q *ᵥ 1 = c • 1 := by
      funext a
      rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, hc, pairSample_mulVec_one hP,
        pairSample_mulVec_one hP, hq a a₀]
    have herm : (pairSample P k q).IsHermitian :=
      pairMatrix_isHermitian (fun s => isStarProjection_band hP _) proj
    have real : (c.re : ℂ) = c := by
      have e : c = ∑ b, pairSample P k q a₀ b := by simp [hc, mulVec, dotProduct]
      refine Complex.conj_eq_iff_re.1 ?_
      have col : ∀ a, ∑ b, pairSample P k q b a = conj c := by
        intro a
        have : ∑ b, pairSample P k q a b = c := by
          have := congrFun all a
          simpa [mulVec, dotProduct] using this
        rw [← this, map_sum]
        exact sum_congr rfl fun b _ => (herm.apply b a).symm
      have total : (Fintype.card α : ℂ) * conj c = Fintype.card α * c := by
        have h1 : ∑ a, ∑ b, pairSample P k q b a = ∑ a, ∑ b, pairSample P k q a b := sum_comm
        have h2 : ∀ a, ∑ b, pairSample P k q a b = c := fun a => by
          have := congrFun all a
          simpa [mulVec, dotProduct] using this
        simpa only [col, h2, sum_const, card_univ, nsmul_eq_mul] using h1
      exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨a₀⟩).ne') total
    have value : lam q = c.re := by
      rw [hlam]
      simp only [quadForm, all, dotProduct_smul, smul_eq_mul]
      have : star (1 : α → ℂ) ⬝ᵥ 1 = (Fintype.card α : ℂ) := by simp [dotProduct]
      rw [this, ← Complex.ofReal_natCast, mul_comm, Complex.re_ofReal_mul,
        mul_div_cancel_left₀ _ n0.ne']
    rw [value, real, all]
  have lam0 : lam 0 = ν := by
    have e : ∑ s, ((P (k s) * P (k s + 0)).trace).re = ∑ s, (P (k s)).trace.re :=
      sum_congr rfl fun s _ => by rw [add_zero, hP.idem]
    rw [hlam]
    simp only [quadForm_pairSample_one hP, e, mean_trace hf]
    rw [mul_div_cancel_left₀ _ n0.ne']
  have zero : pairSample P k 0 = pairMatrix (fun s => P (k s)) fun s => P (k s) := by
    simp only [pairSample, add_zero]
  have top := eventually_quadForm_le_of_eigenvector (M := pairSample P k) (x₀ := 0) (u := 1)
    (l := lam) one_ne_zero
    (fun i j => by
      have c : ∀ a b, Continuous fun x => P x a b := fun a b =>
        continuous_iff_continuousAt.2 fun x => (hP.smooth x).continuousAt a b
      refine Continuous.continuousAt ?_
      simp only [pairSample, pairMatrix, of_apply]
      exact continuous_const.mul (continuous_finsetSum _ fun s _ =>
        ((c i j).comp (continuous_const.add continuous_id)).mul continuous_const))
    (fun q => pairMatrix_isHermitian (fun s => isStarProjection_band hP _) proj) heig
    (fun v => by
      rw [lam0, zero]
      exact quadForm_pairMatrix_le proj proj hf hf v)
    (fun v hv => by
      rw [lam0, zero] at hv
      have e := (quadForm_pairMatrix_eq_iff proj proj hf hf v).1 hv
      have all : {a | v a = v a₀} = Set.univ := hlink _ ⟨a₀, rfl⟩ fun a ha b ⟨s, hs⟩ =>
        (mul_right_cancel₀ hs (e s a b)).trans ha
      refine ⟨v a₀, funext fun a => ?_⟩
      rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      exact Set.eq_univ_iff_forall.1 all a)
  have value : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), E q = -(U * lam q) := by
    filter_upwards [heig, top] with q h1 h2
    refine (h q).unique ⟨⟨1, one_ne_zero, fun _ h => absurd trivial h, ?_⟩, fun w _ => ?_⟩
    · rw [smul_mulVec, h1, smul_smul]
      congr 1
      push_cast
      ring
    · rw [form_neg_smul]
      have := mul_le_mul_of_nonneg_left (h2 w) hU
      linarith
  have E0 := pairSample_energy_zero hP hf hU (h 0)
  have e : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
      U / Fintype.card α * (meanDistance P k q - ![q.1, q.2] ⬝ᵥ meanMetric P k *ᵥ ![q.1, q.2])
        = E q - E 0 - U / Fintype.card α * (![q.1, q.2] ⬝ᵥ meanMetric P k *ᵥ ![q.1, q.2]) := by
    filter_upwards [value] with q hq
    have d : meanDistance P k q = Fintype.card α * ν - Fintype.card α * lam q := by
      simp only [meanDistance, Complex.sub_re, sum_sub_distrib, mul_sub, mean_trace hf, hlam,
        quadForm_pairSample_one hP, mul_div_cancel₀ _ n0.ne']
    rw [hq, E0, d]
    field_simp
    ring
  exact ((isLittleO_mean_distance hP).const_mul_left _).congr' e (EventuallyEq.rfl)

end PhysicsMath.CondensedMatter.FlatBandPairs
