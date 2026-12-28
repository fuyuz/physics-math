module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import PhysicsMath.Mathematics.ToeplitzMatrices

/-!
# Szegő's first limit theorem for bounded symbols

For a real bounded measurable function `g` and a continuous function `φ`, the mean of `φ` over
the eigenvalues of the Toeplitz matrix `T_N(g)` tends to the mean of `φ ∘ g` over the interval.
The symbol need not be continuous. Pure mathematics; no physical assumption is used.

The proof compares `T_N(g)^k` with `T_N(g^k)`. The difference of `T_N(f) T_N(g)` and `T_N(f g)`
consists of the modes outside the first `N`, and there are only `o(N)` of them in the
Hilbert–Schmidt sense.

## Main results
- `tendsto_trace_toeplitzMatrix_pow`: `(1/N) Tr T_N(g)^k → (b - a)⁻¹ ∫ g^k`
- `tendsto_sum_eigenvalues_toeplitzMatrix`: **Szegő's first limit theorem**

## References
- G. Szegő, *Ein Grenzwertsatz über die Toeplitzschen Determinanten einer reellen positiven
  Funktion*, Math. Ann. **76**, 490 (1915)
-/

@[expose] public section

open MeasureTheory Filter Finset Matrix
open scoped Topology ComplexConjugate

namespace PhysicsMath.Mathematics

variable {a b : ℝ} {hab : a < b} {f g : ℝ → ℂ}

/-- The mean of `|f|²` over the interval. -/
private noncomputable def meanSq (a b : ℝ) (f : ℝ → ℂ) : ℝ := (b - a)⁻¹ * ∫ x in a..b, ‖f x‖ ^ 2

private theorem meanSq_le (hab : a < b) (hf : IsBoundedSymbol f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) :
    meanSq a b f ≤ B ^ 2 := by
  have h : ∫ x in a..b, ‖f x‖ ^ 2 ≤ ∫ _ in a..b, B ^ 2 := by
    refine intervalIntegral.integral_mono_on hab.le ?_ intervalIntegrable_const
      fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hB x) 2
    refine (intervalIntegrable_const (c := B ^ 2)).mono_fun'
      (hf.measurable.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB x) 2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.2 (sub_pos.2 hab).le)).trans_eq ?_
  rw [inv_mul_cancel_left₀ (sub_pos.2 hab).ne']

/-- Bessel's inequality for finitely many coefficients of a shifted sum. -/
private theorem sum_norm_sq_bandCoeff_shift_le (hf : IsBoundedSymbol f) {B : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) {N : ℕ} (v : Fin N → ℂ) (R : Finset ℤ) :
    ∑ r ∈ R, ‖∑ t : Fin N, bandCoeff hab f (r - t) * v t‖ ^ 2 ≤ B ^ 2 * ∑ t, ‖v t‖ ^ 2 := by
  set V : ℝ → ℂ := fun x => ∑ t : Fin N, v t * bandWave a b t x with hV
  have hVb : IsBoundedSymbol V :=
    IsBoundedSymbol.sum _ fun t _ => (IsBoundedSymbol.const _).mul (isBoundedSymbol_bandWave a b _)
  have hcoef : ∀ r : ℤ, ∑ t : Fin N, bandCoeff hab f (r - t) * v t
      = bandCoeff hab (fun x => V x * f x) r := by
    intro r
    have h : ∀ s : Finset (Fin N), bandCoeff hab
          (fun x => ∑ t ∈ s, v t * (bandWave a b t x * f x)) r
        = ∑ t ∈ s, bandCoeff hab f (r - t) * v t := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [sum_empty]
        simpa using bandCoeff_const_mul (hab := hab) 0 (fun _ => 0) r
      | insert i s hi ih =>
        simp only [sum_insert hi]
        rw [bandCoeff_add ((IsBoundedSymbol.const _).mul ((isBoundedSymbol_bandWave a b _).mul hf))
          (IsBoundedSymbol.sum _ fun t _ => (IsBoundedSymbol.const _).mul
            ((isBoundedSymbol_bandWave a b _).mul hf)), ih, bandCoeff_const_mul,
          bandCoeff_bandWave_mul, mul_comm (v i)]
    rw [← h]
    congr 1
    funext x
    rw [hV, sum_mul]
    exact sum_congr rfl fun t _ => (mul_assoc _ _ _).symm
  simp only [hcoef]
  have hVf := hVb.mul hf
  refine (sum_le_hasSum R (fun _ _ => sq_nonneg _) (hasSum_norm_sq_bandCoeff hVf)).trans ?_
  -- the norm of `V` is that of `v`
  have hnorm : (b - a)⁻¹ * ∫ x in a..b, ‖V x‖ ^ 2 = ∑ t, ‖v t‖ ^ 2 := by
    have h := star_dotProduct_toeplitzMatrix_mulVec (hab := hab) (IsBoundedSymbol.const 1) N v
    have h1 : toeplitzMatrix hab (fun _ => 1) N = 1 := by
      ext s t
      simp only [toeplitzMatrix, of_apply, bandCoeff_one, sub_eq_zero, Int.natCast_inj,
        Fin.val_inj]
      exact (Matrix.one_apply).symm
    have h2 : star v ⬝ᵥ v = ((∑ t, ‖v t‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [Complex.ofReal_pow, ← Complex.conj_mul', Pi.star_apply, starRingEnd_apply]
    rw [h1, one_mulVec, h2] at h
    simp only [one_mul] at h
    rw [intervalIntegral.integral_ofReal, Complex.real_smul, ← Complex.ofReal_mul,
      Complex.ofReal_inj] at h
    exact h.symm
  rw [← hnorm, smul_eq_mul, mul_left_comm (B ^ 2), ← intervalIntegral.integral_const_mul (B ^ 2)]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hab.le ?_ ?_ fun x _ => ?_)
    (inv_nonneg.2 (sub_pos.2 hab).le)
  · refine ((hVf.mul hVf.star).intervalIntegrable a b).norm.congr fun x _ => ?_
    rw [norm_mul, RCLike.norm_conj, sq]
  · refine IntervalIntegrable.const_mul ?_ _
    refine ((hVb.mul hVb.star).intervalIntegrable a b).norm.congr fun x _ => ?_
    rw [norm_mul, RCLike.norm_conj, sq]
  · rw [norm_mul, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB x) 2) (sq_nonneg _)

/-- The part of the coefficients of `f` that leaves the first `N` modes. -/
private noncomputable def leak (hab : a < b) (f : ℝ → ℂ) (N : ℕ) : ℝ :=
  N * meanSq a b f - ∑ s : Fin N, ∑ r : Fin N, ‖bandCoeff hab f ((s : ℤ) - r)‖ ^ 2

private theorem hasSum_norm_sq_bandCoeff_sub (hf : IsBoundedSymbol f) (s : ℤ) :
    HasSum (fun r => ‖bandCoeff hab f (s - r)‖ ^ 2) (meanSq a b f) := by
  have h := (Equiv.subLeft s).hasSum_iff.2 (hasSum_norm_sq_bandCoeff (hab := hab) hf)
  exact h

private theorem tendsto_leak_div (hf : IsBoundedSymbol f) :
    Tendsto (fun N : ℕ => leak hab f N / N) atTop (𝓝 0) := by
  have h := tendsto_sum_bandCoeff_div (hab := hab) hf hf.star
  have hterm : ∀ s t : ℤ, bandCoeff hab f (s - t) * bandCoeff hab (fun x => conj (f x)) (t - s)
      = ((‖bandCoeff hab f (s - t)‖ ^ 2 : ℝ) : ℂ) := by
    intro s t
    rw [← neg_sub s t, ← conj_bandCoeff, Complex.mul_conj', Complex.ofReal_pow]
  have hlim : (b - a)⁻¹ • ∫ x in a..b, f x * conj (f x) = (meanSq a b f : ℂ) := by
    simp only [Complex.mul_conj', ← Complex.ofReal_pow]
    rw [intervalIntegral.integral_ofReal, Complex.real_smul, ← Complex.ofReal_mul, meanSq]
  simp only [hterm, hlim, ← Complex.ofReal_sum] at h
  have h' : Tendsto (fun N : ℕ => (∑ s ∈ range N, ∑ t ∈ range N,
      ‖bandCoeff hab f (s - t)‖ ^ 2) / N) atTop (𝓝 (meanSq a b f)) := by
    refine Complex.isometry_ofReal.isEmbedding.tendsto_nhds_iff.2 (h.congr fun N => ?_)
    simp only [Function.comp_apply, Complex.ofReal_div, Complex.ofReal_natCast]
  have h0 := h'.const_sub (meanSq a b f)
  rw [sub_self] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hsum : ∑ s : Fin N, ∑ r : Fin N, ‖bandCoeff hab f ((s : ℤ) - r)‖ ^ 2
      = ∑ s ∈ range N, ∑ t ∈ range N, ‖bandCoeff hab f (s - t)‖ ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range
      fun s : ℕ => ∑ t ∈ range N, ‖bandCoeff hab f ((s : ℤ) - t)‖ ^ 2]
    exact sum_congr rfl fun s _ => Fin.sum_univ_eq_sum_range
      (fun t : ℕ => ‖bandCoeff hab f (((s : ℕ) : ℤ) - t)‖ ^ 2) N
  rw [leak, hsum]
  field_simp

/-- **The Hilbert–Schmidt estimate**: `Tr (M (T_N(f) T_N(g) - T_N(f g)))` is small. -/
private theorem norm_trace_mul_defect_le (hf : IsBoundedSymbol f) (hg : IsBoundedSymbol g)
    {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    ‖(M * (toeplitzMatrix hab f N * toeplitzMatrix hab g N
        - toeplitzMatrix hab (fun x => f x * g x) N)).trace‖ ^ 2
      ≤ leak hab f N * (B ^ 2 * ∑ t, ∑ s, ‖M t s‖ ^ 2) := by
  set R : Finset ℤ := univ.image fun r : Fin N => (r : ℤ) with hR
  have hinj : Set.InjOn (fun r : Fin N => (r : ℤ)) (univ : Finset (Fin N)) := fun x _ y _ h =>
    Fin.val_injective (Int.ofNat_injective h)
  set A : Fin N → ℤ → ℂ := fun s r => bandCoeff hab f ((s : ℤ) - r) with hA
  set V : Fin N → ℤ → ℂ := fun s r => ∑ t : Fin N, bandCoeff hab g (r - t) * M t s with hV
  -- the defect consists of the modes outside `R`
  have hprod : ∀ s t : ℤ, HasSum (fun r => bandCoeff hab f (s - r) * bandCoeff hab g (r - t))
      (bandCoeff hab (fun x => f x * g x) (s - t)) := by
    intro s t
    have hw := (isBoundedSymbol_bandWave a b (-(s - t))).mul hg
    have h := hasSum_bandCoeff_mul (hab := hab) hf hw
    have hval : (b - a)⁻¹ • ∫ x in a..b, f x * (bandWave a b (-(s - t)) x * g x)
        = bandCoeff hab (fun x => f x * g x) (s - t) := by
      rw [bandCoeff_eq_integral]
      congr 1
      exact intervalIntegral.integral_congr fun x _ => by ring
    rw [hval] at h
    refine (Equiv.subLeft s).hasSum_iff.1 (h.congr_fun fun m => ?_)
    simp only [Function.comp_apply, Equiv.subLeft_apply, sub_sub_cancel]
    rw [bandCoeff_bandWave_mul]
    congr 2
    ring
  have hD : ∀ s t : Fin N, (toeplitzMatrix hab f N * toeplitzMatrix hab g N
        - toeplitzMatrix hab (fun x => f x * g x) N) s t
      = -∑' r : {r : ℤ // r ∉ R}, A s r * bandCoeff hab g (r - t) := by
    intro s t
    have h := (hprod s t).summable.sum_add_tsum_subtype_compl R
    rw [(hprod s t).tsum_eq, hR, sum_image hinj] at h
    rw [Matrix.sub_apply, Matrix.mul_apply]
    simp only [toeplitzMatrix, of_apply]
    rw [← h]
    rw [sub_add_cancel_left]
  have hAsum : ∀ s, Summable fun r : {r : ℤ // r ∉ R} => ‖A s r‖ ^ 2 := fun s =>
    (hasSum_norm_sq_bandCoeff_sub hf s).summable.subtype _
  have hVsum : ∀ s, Summable (fun r : {r : ℤ // r ∉ R} => ‖V s r‖ ^ 2) ∧
      ∑' r : {r : ℤ // r ∉ R}, ‖V s r‖ ^ 2 ≤ B ^ 2 * ∑ t, ‖M t s‖ ^ 2 := by
    intro s
    have hle : ∀ S : Finset ℤ, ∑ r ∈ S, ‖V s r‖ ^ 2 ≤ B ^ 2 * ∑ t, ‖M t s‖ ^ 2 := fun S =>
      sum_norm_sq_bandCoeff_shift_le hg hB (fun t => M t s) S
    have hs : Summable fun r => ‖V s r‖ ^ 2 := summable_of_sum_le (fun _ => sq_nonneg _) hle
    exact ⟨hs.subtype _, (hs.tsum_subtype_le _ {r | r ∉ R} fun _ => sq_nonneg _).trans
      (hs.tsum_le_of_sum_le hle)⟩
  have hAV : ∀ s, Summable fun r : {r : ℤ // r ∉ R} => ‖A s r‖ * ‖V s r‖ := fun s =>
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun r => by nlinarith [sq_nonneg (‖A s r‖ - ‖V s r‖)]) ((hAsum s).add (hVsum s).1)
  have htr : (M * (toeplitzMatrix hab f N * toeplitzMatrix hab g N
        - toeplitzMatrix hab (fun x => f x * g x) N)).trace
      = -∑ s, ∑' r : {r : ℤ // r ∉ R}, A s r * V s r := by
    rw [trace_mul_comm, Matrix.trace]
    simp only [diag_apply]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun s _ => ?_
    have hs : ∀ t : Fin N, Summable fun r : {r : ℤ // r ∉ R} =>
        A s r * bandCoeff hab g (r - t) * M t s := fun t =>
      ((hprod s t).summable.subtype _).mul_right _
    rw [Matrix.mul_apply]
    simp only [hD, neg_mul, sum_neg_distrib, ← tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun t _ => hs t]
    congr 1
    refine tsum_congr fun r => ?_
    rw [hV, mul_sum]
    exact sum_congr rfl fun t _ => mul_assoc _ _ _
  -- Cauchy–Schwarz
  have hleak : ∑ s, ∑' r : {r : ℤ // r ∉ R}, ‖A s r‖ ^ 2 = leak hab f N := by
    have h : ∀ s : Fin N, ∑' r : {r : ℤ // r ∉ R}, ‖A s r‖ ^ 2
        = meanSq a b f - ∑ r : Fin N, ‖bandCoeff hab f ((s : ℤ) - r)‖ ^ 2 := by
      intro s
      have h' := (hasSum_norm_sq_bandCoeff_sub (hab := hab)
        hf s).summable.sum_add_tsum_subtype_compl
        R
      rw [(hasSum_norm_sq_bandCoeff_sub hf s).tsum_eq, hR, sum_image hinj] at h'
      exact eq_sub_of_add_eq' h'
    simp only [h]
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, leak]
  set α : Fin N → ℝ := fun s => ∑' r : {r : ℤ // r ∉ R}, ‖A s r‖ ^ 2 with hα
  set β : Fin N → ℝ := fun s => ∑' r : {r : ℤ // r ∉ R}, ‖V s r‖ ^ 2 with hβ
  have hα0 : ∀ s, 0 ≤ α s := fun s => tsum_nonneg fun _ => sq_nonneg _
  have hβ0 : ∀ s, 0 ≤ β s := fun s => tsum_nonneg fun _ => sq_nonneg _
  have h1 : ∀ s, ‖∑' r : {r : ℤ // r ∉ R}, A s r * V s r‖ ≤ Real.sqrt (α s) * Real.sqrt (β s) := by
    intro s
    refine (norm_tsum_le_tsum_norm (by simpa only [norm_mul] using hAV s)).trans ?_
    simp only [norm_mul]
    refine (hAV s).tsum_le_of_sum_le fun S => ?_
    refine (Real.sum_mul_le_sqrt_mul_sqrt S _ _).trans ?_
    exact mul_le_mul (Real.sqrt_le_sqrt ((hAsum s).sum_le_tsum S fun _ _ => sq_nonneg _))
      (Real.sqrt_le_sqrt ((hVsum s).1.sum_le_tsum S fun _ _ => sq_nonneg _))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h2 : ‖(M * (toeplitzMatrix hab f N * toeplitzMatrix hab g N
        - toeplitzMatrix hab (fun x => f x * g x) N)).trace‖
      ≤ Real.sqrt (∑ s, α s) * Real.sqrt (∑ s, β s) := by
    rw [htr, norm_neg]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun s _ => h1 s).trans ?_)
    exact Real.sum_sqrt_mul_sqrt_le _ hα0 hβ0
  refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
  rw [mul_pow, Real.sq_sqrt (sum_nonneg fun s _ => hα0 s),
    Real.sq_sqrt (sum_nonneg fun s _ => hβ0 s), hleak]
  refine mul_le_mul_of_nonneg_left ?_ (hleak ▸ sum_nonneg fun s _ => hα0 s)
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun s _ => (hVsum s).2

/-! ### Powers of a Toeplitz matrix of a real symbol -/

variable {r : ℝ → ℝ}

/-- The trace of a power of a Hermitian matrix is the sum of the powers of the eigenvalues. -/
private theorem trace_pow_eq_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i, (hA.eigenvalues i : ℂ) ^ k := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hU
  set D : Matrix n n ℂ := diagonal fun i => (hA.eigenvalues i : ℂ) with hD
  have h1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have h2 : U * star U = 1 := Unitary.coe_mul_star_self _
  have h3 : A = U * D * star U := hA.spectral_theorem
  have h4 : ∀ k : ℕ, A ^ k = U * D ^ k * star U := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, h2]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      conv_lhs => arg 2; rw [h3]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, h1, Matrix.one_mul]
  rw [h4, trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul, hD, diagonal_pow,
    trace_diagonal]
  rfl

private theorem sum_norm_sq_pow_toeplitzMatrix_le (hr : IsBoundedSymbol r) {B : ℝ}
    (hB : ∀ x, |r x| ≤ B) (N k : ℕ) :
    ∑ t, ∑ s, ‖(toeplitzMatrix hab (fun x => (r x : ℂ)) N ^ k) t s‖ ^ 2 ≤ N * B ^ (2 * k) := by
  set T := toeplitzMatrix hab (fun x => (r x : ℂ)) N with hT
  have hh : T.IsHermitian := isHermitian_toeplitzMatrix N
  have h1 : ((∑ t, ∑ s, ‖(T ^ k) t s‖ ^ 2 : ℝ) : ℂ) = (T ^ (2 * k)).trace := by
    rw [two_mul, pow_add, Matrix.trace, Complex.ofReal_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
    refine sum_congr rfl fun s _ => ?_
    have h : (T ^ k) s t = conj ((T ^ k) t s) := by
      rw [starRingEnd_apply]
      exact ((hh.pow k).apply s t).symm
    rw [h, Complex.mul_conj', Complex.ofReal_pow]
  rw [trace_pow_eq_sum_eigenvalues hh] at h1
  have h2 : ∑ t, ∑ s, ‖(T ^ k) t s‖ ^ 2 = ∑ i, hh.eigenvalues i ^ (2 * k) := by
    exact_mod_cast h1
  rw [h2]
  refine (sum_le_sum fun i _ => ?_).trans_eq (by rw [sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul])
  have h := eigenvalues_toeplitzMatrix_mem_Icc (hab := hab) hr (l := -B) (u := B)
    (fun x => (abs_le.1 (hB x)).1) (fun x => (abs_le.1 (hB x)).2) N i
  rw [pow_mul, pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) (sq_le_sq' h.1 h.2) k

private theorem tendsto_trace_pow_mul_toeplitzMatrix (hr : IsBoundedSymbol r) (k : ℕ)
    (hf : IsBoundedSymbol f) :
    Tendsto (fun N : ℕ => (toeplitzMatrix hab (fun x => (r x : ℂ)) N ^ k
        * toeplitzMatrix hab f N).trace / N) atTop
      (𝓝 ((b - a)⁻¹ • ∫ x in a..b, (r x : ℂ) ^ k * f x)) := by
  induction k generalizing f with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    have h : (toeplitzMatrix hab f N).trace = N * bandCoeff hab f 0 := by
      simp [Matrix.trace, toeplitzMatrix]
    rw [pow_zero, Matrix.one_mul, h, mul_div_cancel_left₀ _ hN0, bandCoeff_eq_integral]
    simp
  | succ k ih =>
    obtain ⟨B, hB⟩ := hr.exists_bound
    simp only [Real.norm_eq_abs] at hB
    have hrc := hr.ofReal
    obtain ⟨C, hC⟩ := hf.exists_bound
    set D : ∀ N : ℕ, ℂ := fun N => (toeplitzMatrix hab (fun x => (r x : ℂ)) N ^ k
      * (toeplitzMatrix hab (fun x => (r x : ℂ)) N * toeplitzMatrix hab f N
        - toeplitzMatrix hab (fun x => (r x : ℂ) * f x) N)).trace with hD
    have hsplit : ∀ N : ℕ, (toeplitzMatrix hab (fun x => (r x : ℂ)) N ^ (k + 1)
          * toeplitzMatrix hab f N).trace / N
        = (toeplitzMatrix hab (fun x => (r x : ℂ)) N ^ k
            * toeplitzMatrix hab (fun x => (r x : ℂ) * f x) N).trace / N + D N / N := by
      intro N
      rw [hD]
      dsimp only
      rw [← add_div, ← trace_add, ← Matrix.mul_add, add_sub_cancel, pow_succ, Matrix.mul_assoc]
    have hD0 : Tendsto (fun N : ℕ => D N / N) atTop (𝓝 0) := by
      have hbound : ∀ N : ℕ, ‖D N / N‖
          ≤ Real.sqrt (leak hab (fun x => (r x : ℂ)) N / N * (C ^ 2 * B ^ (2 * k))) := by
        intro N
        refine Real.le_sqrt_of_sq_le ?_
        rcases Nat.eq_zero_or_pos N with hN | hN
        · subst hN
          simp
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
        have h := norm_trace_mul_defect_le (hab := hab) hrc hf hC
          (toeplitzMatrix hab (fun x => (r x : ℂ)) N ^ k)
        have hF := sum_norm_sq_pow_toeplitzMatrix_le (hab := hab) hr hB N k
        have hleak : 0 ≤ leak hab (fun x => (r x : ℂ)) N := by
          have h0 := norm_trace_mul_defect_le (hab := hab) (N := N) hrc
            (IsBoundedSymbol.const 1) (B := 1) (fun _ => by simp) 1
          have h1 : ∑ t : Fin N, ∑ s : Fin N, ‖(1 : Matrix (Fin N) (Fin N) ℂ) t s‖ ^ 2 = N := by
            simp [Matrix.one_apply, apply_ite]
          rw [h1, one_pow, one_mul] at h0
          exact nonneg_of_mul_nonneg_left ((sq_nonneg _).trans h0)
            (by rw [one_mul]; exact Nat.cast_pos.2 hN)
        rw [norm_div, Complex.norm_natCast, div_pow, div_le_iff₀ (by positivity)]
        refine h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF (sq_nonneg _))
          hleak).trans_eq ?_)
        field_simp
      refine squeeze_zero_norm hbound ?_
      have h := ((tendsto_leak_div (hab := hab) hrc).mul_const (C ^ 2 * B ^ (2 * k))).sqrt
      rwa [zero_mul, Real.sqrt_zero] at h
    have h := (ih (hrc.mul hf)).add hD0
    rw [add_zero] at h
    have hval : (∫ x in a..b, (r x : ℂ) ^ k * ((r x : ℂ) * f x))
        = ∫ x in a..b, (r x : ℂ) ^ (k + 1) * f x :=
      intervalIntegral.integral_congr fun x _ => by ring
    rw [hval] at h
    exact h.congr fun N => (hsplit N).symm

/-- **The moments**: `(1/N) Tr T_N(r)^k → (b - a)⁻¹ ∫ r^k`. -/
theorem tendsto_trace_toeplitzMatrix_pow (hr : IsBoundedSymbol r) (k : ℕ) :
    Tendsto (fun N : ℕ => (toeplitzMatrix hab (fun x => (r x : ℂ)) N ^ k).trace / N) atTop
      (𝓝 (((b - a)⁻¹ * ∫ x in a..b, r x ^ k : ℝ) : ℂ)) := by
  have h := tendsto_trace_pow_mul_toeplitzMatrix (hab := hab) hr k (IsBoundedSymbol.const 1)
  have h1 : ∀ N, toeplitzMatrix hab (fun _ => 1) N = 1 := fun N => by
    ext s t
    simp only [toeplitzMatrix, of_apply, bandCoeff_one, sub_eq_zero, Int.natCast_inj, Fin.val_inj]
    exact (Matrix.one_apply).symm
  have h2 : (b - a)⁻¹ • ∫ x in a..b, (r x : ℂ) ^ k * 1
      = (((b - a)⁻¹ * ∫ x in a..b, r x ^ k : ℝ) : ℂ) := by
    simp only [mul_one, ← Complex.ofReal_pow]
    rw [intervalIntegral.integral_ofReal, Complex.real_smul, ← Complex.ofReal_mul]
  simpa only [h1, Matrix.mul_one, h2] using h

/-- **Szegő's first limit theorem**: the mean of `φ` over the eigenvalues of `T_N(r)` tends to the
mean of `φ ∘ r`, for a real bounded symbol `r` with values in `[l, u]` and `φ` continuous there. -/
theorem tendsto_sum_eigenvalues_toeplitzMatrix (hr : IsBoundedSymbol r) {l u : ℝ}
    (hl : ∀ x, l ≤ r x) (hu : ∀ x, r x ≤ u) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc l u)) :
    Tendsto (fun N : ℕ => (∑ i, φ ((isHermitian_toeplitzMatrix (hab := hab) (g := r)
        N).eigenvalues i)) / N) atTop (𝓝 ((b - a)⁻¹ * ∫ x in a..b, φ (r x))) := by
  set ev : ∀ N : ℕ, Fin N → ℝ := fun N =>
    (isHermitian_toeplitzMatrix (hab := hab) (g := r) N).eigenvalues
  have hmem : ∀ N i, ev N i ∈ Set.Icc l u := fun N i =>
    eigenvalues_toeplitzMatrix_mem_Icc hr hl hu N i
  have hint : ∀ p : Polynomial ℝ, IntervalIntegrable (fun x => p.eval (r x)) volume a b := by
    intro p
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (p.continuous.continuousOn (s := Set.Icc l u))
    exact (intervalIntegrable_const (c := C)).mono_fun'
      (p.continuous.measurable.comp hr.measurable).aestronglyMeasurable
      (Eventually.of_forall fun x => hC _ ⟨hl x, hu x⟩)
  have hpoly : ∀ p : Polynomial ℝ, Tendsto (fun N : ℕ => (∑ i, p.eval (ev N i)) / N) atTop
      (𝓝 ((b - a)⁻¹ * ∫ x in a..b, p.eval (r x))) := by
    intro p
    have hk : ∀ k, Tendsto (fun N : ℕ => (∑ i, ev N i ^ k) / N) atTop
        (𝓝 ((b - a)⁻¹ * ∫ x in a..b, r x ^ k)) := by
      intro k
      refine Complex.isometry_ofReal.isEmbedding.tendsto_nhds_iff.2
        ((tendsto_trace_toeplitzMatrix_pow (hab := hab) hr k).congr fun N => ?_)
      rw [Function.comp_apply, trace_pow_eq_sum_eigenvalues (isHermitian_toeplitzMatrix N),
        Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
      simp only [Complex.ofReal_pow, ev]
    have h := tendsto_finsetSum (range (p.natDegree + 1)) fun k _ => (hk k).const_mul (p.coeff k)
    have h1 : ∀ N : ℕ, ∑ k ∈ range (p.natDegree + 1), p.coeff k * ((∑ i, ev N i ^ k) / N)
        = (∑ i, p.eval (ev N i)) / N := by
      intro N
      simp only [Polynomial.eval_eq_sum_range, ← mul_div_assoc, mul_sum, ← sum_div]
      rw [sum_comm]
    have h2 : ∑ k ∈ range (p.natDegree + 1), p.coeff k * ((b - a)⁻¹ * ∫ x in a..b, r x ^ k)
        = (b - a)⁻¹ * ∫ x in a..b, p.eval (r x) := by
      simp only [Polynomial.eval_eq_sum_range]
      rw [intervalIntegral.integral_finsetSum fun k _ => ?_, mul_sum]
      · exact sum_congr rfl fun k _ => by
          rw [intervalIntegral.integral_const_mul]
          ring
      · have h := hint (Polynomial.X ^ k)
        simp only [Polynomial.eval_pow, Polynomial.eval_X] at h
        exact h.const_mul _
    simp only [h1, h2] at h
    exact h
  have hφi : IntervalIntegrable (fun x => φ (r x)) volume a b := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
    have hc : Continuous fun y => φ (Set.projIcc l u ((hl a).trans (hu a)) y) :=
      hφ.comp_continuous (continuous_subtypeVal.comp continuous_projIcc) fun y =>
        (Set.projIcc l u _ y).2
    refine (intervalIntegrable_const (c := C)).mono_fun' ?_
      (Eventually.of_forall fun x => hC _ ⟨hl x, hu x⟩)
    refine (hc.measurable.comp hr.measurable).aestronglyMeasurable.congr
      (Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply, Set.projIcc_of_mem _ (show r x ∈ Set.Icc l u from
      ⟨hl x, hu x⟩)]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn l u φ hφ (ε / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 (hpoly p) (ε / 3) (by positivity),
    eventually_gt_atTop 0] with N hN hN0
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have h1 : dist ((∑ i, φ (ev N i)) / N) ((∑ i, p.eval (ev N i)) / N) ≤ ε / 3 := by
    rw [Real.dist_eq, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hNr, div_le_iff₀ hNr]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => ε / 3) fun i _ => ?_).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]))
    rw [abs_sub_comm]
    exact (hp _ (hmem N i)).le
  have h2 : dist ((b - a)⁻¹ * ∫ x in a..b, p.eval (r x))
      ((b - a)⁻¹ * ∫ x in a..b, φ (r x)) ≤ ε / 3 := by
    have hW : 0 < (b - a)⁻¹ := inv_pos.2 (sub_pos.2 hab)
    rw [Real.dist_eq, ← mul_sub, ← intervalIntegral.integral_sub (hint p) hφi, abs_mul,
      abs_of_pos hW]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := ε / 3)
      (f := fun x => p.eval (r x) - φ (r x)) fun x _ => (hp _ ⟨hl x, hu x⟩).le
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.2 hab)] at h
    refine (mul_le_mul_of_nonneg_left h hW.le).trans_eq ?_
    rw [mul_left_comm, inv_mul_cancel₀ (sub_pos.2 hab).ne', mul_one]
  calc dist ((∑ i, φ (ev N i)) / N) ((b - a)⁻¹ * ∫ x in a..b, φ (r x))
      ≤ dist ((∑ i, φ (ev N i)) / N) ((∑ i, p.eval (ev N i)) / N)
        + dist ((∑ i, p.eval (ev N i)) / N) ((b - a)⁻¹ * ∫ x in a..b, p.eval (r x))
        + dist ((b - a)⁻¹ * ∫ x in a..b, p.eval (r x)) ((b - a)⁻¹ * ∫ x in a..b, φ (r x)) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt h1 hN) h2
    _ = ε := by ring

end PhysicsMath.Mathematics
