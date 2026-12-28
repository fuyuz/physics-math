module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Toeplitz matrices of bounded symbols

For a function `f` on an interval `(a, b]`, `bandCoeff hab f n` is its `n`-th Fourier
coefficient, and `toeplitzMatrix hab f N` the `N × N` matrix with the entries `bandCoeff (s - t)`.
The symbols here are bounded and measurable, not necessarily continuous. Pure mathematics; no
physical assumption is used.

## Main results
- `hasSum_bandCoeff_mul`: Parseval's identity for a product of two functions
- `tendsto_sum_bandCoeff_div`: `(1/N) ∑_{s,t<N} â(s-t) b̂(t-s) → (b - a)⁻¹ ∫ a b`
  (Fejér's kernel)
- `eigenvalues_toeplitzMatrix_mem_Icc`: the eigenvalues lie in the range of a real symbol

Szegő's limit theorem is in `SzegoLimit`.
-/

@[expose] public section

open MeasureTheory Filter Finset Matrix
open scoped Topology ComplexConjugate

namespace PhysicsMath.Mathematics

variable {a b : ℝ} {hab : a < b} {f g h : ℝ → ℂ}

/-- A bounded measurable function on the line. -/
structure IsBoundedSymbol {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (f : ℝ → E) :
    Prop where
  measurable : Measurable f
  exists_bound : ∃ C, ∀ x, ‖f x‖ ≤ C

namespace IsBoundedSymbol

theorem const (c : ℂ) : IsBoundedSymbol fun _ => c := ⟨measurable_const, ‖c‖, fun _ => le_rfl⟩

theorem add (hf : IsBoundedSymbol f) (hg : IsBoundedSymbol g) :
    IsBoundedSymbol fun x => f x + g x := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  obtain ⟨D, hD⟩ := hg.exists_bound
  exact ⟨hf.measurable.add hg.measurable, C + D, fun x =>
    (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem sub (hf : IsBoundedSymbol f) (hg : IsBoundedSymbol g) :
    IsBoundedSymbol fun x => f x - g x := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  obtain ⟨D, hD⟩ := hg.exists_bound
  exact ⟨hf.measurable.sub hg.measurable, C + D, fun x =>
    (norm_sub_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem mul (hf : IsBoundedSymbol f) (hg : IsBoundedSymbol g) :
    IsBoundedSymbol fun x => f x * g x := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  obtain ⟨D, hD⟩ := hg.exists_bound
  refine ⟨hf.measurable.mul hg.measurable, C * D, fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))

theorem star (hf : IsBoundedSymbol f) : IsBoundedSymbol fun x => conj (f x) := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  exact ⟨Complex.continuous_conj.measurable.comp hf.measurable, C, fun x =>
    (RCLike.norm_conj (f x)).trans_le (hC x)⟩

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℂ} (hF : ∀ i ∈ s, IsBoundedSymbol (F i)) :
    IsBoundedSymbol fun x => ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hF i (mem_insert_self _ _)).add (ih fun j hj => hF j (mem_insert_of_mem hj))

theorem ofReal {r : ℝ → ℝ} (hr : IsBoundedSymbol r) : IsBoundedSymbol fun x => (r x : ℂ) := by
  obtain ⟨C, hC⟩ := hr.exists_bound
  exact ⟨Complex.measurable_ofReal.comp hr.measurable, C, fun x =>
    (Complex.norm_real _).trans_le (hC x)⟩

theorem intervalIntegrable (hf : IsBoundedSymbol f) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  exact (intervalIntegrable_const (c := C)).mono_fun' hf.measurable.aestronglyMeasurable
    (Eventually.of_forall hC)

theorem intervalIntegrable_real {r : ℝ → ℝ} (hr : IsBoundedSymbol r) (a b : ℝ) :
    IntervalIntegrable r volume a b := by
  obtain ⟨C, hC⟩ := hr.exists_bound
  exact (intervalIntegrable_const (c := C)).mono_fun' hr.measurable.aestronglyMeasurable
    (Eventually.of_forall hC)

theorem memLp (hf : IsBoundedSymbol f) (a b : ℝ) :
    MemLp f 2 (volume.restrict (Set.Ioc a b)) := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  exact MemLp.of_bound hf.measurable.aestronglyMeasurable C (Eventually.of_forall hC)

end IsBoundedSymbol

/-! ### Fourier coefficients -/

/-- The `n`-th Fourier coefficient `(b - a)⁻¹ ∫ e^{-2πinx/(b-a)} f x` on the interval. -/
noncomputable def bandCoeff (hab : a < b) (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  AddCircle.fourierCoeffOn hab f n

/-- The `n`-th exponential `e^{2πinx/(b-a)}`. -/
noncomputable def bandWave (a b : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * n * x / (b - a))

theorem norm_bandWave (a b : ℝ) (n : ℤ) (x : ℝ) : ‖bandWave a b n x‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * n * x / (b - a)
      = ((2 * Real.pi * n * x / (b - a) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [bandWave, h, Complex.norm_exp_ofReal_mul_I]

theorem isBoundedSymbol_bandWave (a b : ℝ) (n : ℤ) : IsBoundedSymbol (bandWave a b n) := by
  refine ⟨Continuous.measurable ?_, 1, fun x => (norm_bandWave a b n x).le⟩
  unfold bandWave
  fun_prop

theorem bandWave_mul (a b : ℝ) (m n : ℤ) (x : ℝ) :
    bandWave a b m x * bandWave a b n x = bandWave a b (m + n) x := by
  rw [bandWave, bandWave, bandWave, ← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp] theorem bandWave_zero (a b : ℝ) (x : ℝ) : bandWave a b 0 x = 1 := by simp [bandWave]

theorem conj_bandWave (a b : ℝ) (n : ℤ) (x : ℝ) :
    conj (bandWave a b n x) = bandWave a b (-n) x := by
  rw [bandWave, bandWave, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
    map_intCast]
  push_cast
  ring

theorem bandCoeff_eq_integral (f : ℝ → ℂ) (n : ℤ) :
    bandCoeff hab f n = (b - a)⁻¹ • ∫ x in a..b, bandWave a b (-n) x * f x := by
  rw [bandCoeff, AddCircle.fourierCoeffOn_eq_integral, one_div]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [AddCircle.fourier_coe_apply, smul_eq_mul, bandWave]
  congr 2
  push_cast
  ring

theorem bandCoeff_add (hf : IsBoundedSymbol f) (hg : IsBoundedSymbol g) (n : ℤ) :
    bandCoeff hab (fun x => f x + g x) n = bandCoeff hab f n + bandCoeff hab g n := by
  simp only [bandCoeff_eq_integral, mul_add]
  rw [intervalIntegral.integral_add
    (((isBoundedSymbol_bandWave a b _).mul hf).intervalIntegrable _ _)
    (((isBoundedSymbol_bandWave a b _).mul hg).intervalIntegrable _ _), smul_add]

theorem bandCoeff_const_mul (c : ℂ) (f : ℝ → ℂ) (n : ℤ) :
    bandCoeff hab (fun x => c * f x) n = c * bandCoeff hab f n :=
  AddCircle.fourierCoeffOn_const_mul f c n hab

theorem bandCoeff_bandWave_mul (f : ℝ → ℂ) (m n : ℤ) :
    bandCoeff hab (fun x => bandWave a b m x * f x) n = bandCoeff hab f (n - m) := by
  simp only [bandCoeff_eq_integral, ← mul_assoc, bandWave_mul]
  rw [neg_sub, sub_eq_neg_add m n]

/-- The coefficients of a real function. -/
theorem conj_bandCoeff (f : ℝ → ℂ) (n : ℤ) :
    conj (bandCoeff hab f n) = bandCoeff hab (fun x => conj (f x)) (-n) := by
  rw [bandCoeff_eq_integral, bandCoeff_eq_integral, neg_neg, Complex.real_smul,
    Complex.real_smul, map_mul, Complex.conj_ofReal, ← intervalIntegral.intervalIntegral_conj]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [map_mul, conj_bandWave, neg_neg]

theorem bandCoeff_one (n : ℤ) : bandCoeff hab (fun _ => 1) n = if n = 0 then 1 else 0 := by
  have hW : ((b : ℂ) - a) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab.ne')
  split_ifs with hn
  · subst hn
    simp [bandCoeff_eq_integral]
    exact inv_mul_cancel₀ hW
  · have hn' : ((-n : ℤ) : ℂ) ≠ 0 := by exact_mod_cast neg_ne_zero.2 hn
    have hc : (2 * Real.pi * Complex.I * (-n : ℤ) / (b - a) : ℂ) ≠ 0 :=
      div_ne_zero (mul_ne_zero Complex.two_pi_I_ne_zero hn') hW
    have hw : ∀ x : ℝ, bandWave a b (-n) x
        = Complex.exp (2 * Real.pi * Complex.I * (-n : ℤ) / (b - a) * x) := fun x => by
      rw [bandWave]
      congr 1
      ring
    simp only [bandCoeff_eq_integral, mul_one, hw, integral_exp_mul_complex hc]
    have hper : Complex.exp (2 * Real.pi * Complex.I * (-n : ℤ) / (b - a) * b)
        = Complex.exp (2 * Real.pi * Complex.I * (-n : ℤ) / (b - a) * a) := by
      rw [show 2 * Real.pi * Complex.I * (-n : ℤ) / (b - a) * (b : ℂ)
          = 2 * Real.pi * Complex.I * (-n : ℤ) / (b - a) * a
            + (-n : ℤ) * (2 * Real.pi * Complex.I) by field_simp; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self, zero_div, smul_zero]

theorem hasSum_norm_sq_bandCoeff (hf : IsBoundedSymbol f) :
    HasSum (fun n => ‖bandCoeff hab f n‖ ^ 2) ((b - a)⁻¹ • ∫ x in a..b, ‖f x‖ ^ 2) :=
  AddCircle.hasSum_sq_fourierCoeffOn hab (hf.memLp a b)

private theorem mul_conj_eq_polarization (x y : ℂ) :
    x * conj y = 4⁻¹ * ((‖x + y‖ ^ 2 : ℝ) - (‖x + -1 * y‖ ^ 2 : ℝ)
      + Complex.I * (‖x + Complex.I * y‖ ^ 2 : ℝ)
      - Complex.I * (‖x + -Complex.I * y‖ ^ 2 : ℝ)) := by
  have h : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := fun z => by
    rw [Complex.mul_conj', Complex.ofReal_pow]
  simp only [h, map_add, map_mul, map_neg, map_one, Complex.conj_I]
  linear_combination ((x * conj y - y * conj x) / 2) * Complex.I_mul_I

/-- **Parseval's identity for a product**: `∑ â(n) b̂(-n) = (b - a)⁻¹ ∫ a b`. -/
theorem hasSum_bandCoeff_mul (hf : IsBoundedSymbol f) (hg : IsBoundedSymbol g) :
    HasSum (fun n => bandCoeff hab f n * bandCoeff hab g (-n))
      ((b - a)⁻¹ • ∫ x in a..b, f x * g x) := by
  set k : ℝ → ℂ := fun x => conj (g x) with hk
  have hkb : IsBoundedSymbol k := hg.star
  have hcoef : ∀ n, bandCoeff hab g (-n) = conj (bandCoeff hab k n) := by
    intro n
    rw [conj_bandCoeff]
    simp only [hk, Complex.conj_conj]
  have hcomb : ∀ c : ℂ, HasSum (fun n => ((‖bandCoeff hab f n + c * bandCoeff hab k n‖ ^ 2 : ℝ)
      : ℂ)) ((b - a)⁻¹ • ∫ x in a..b, ((‖f x + c * k x‖ ^ 2 : ℝ) : ℂ)) := by
    intro c
    have hb := hf.add ((IsBoundedSymbol.const c).mul hkb)
    have h := Complex.hasSum_ofReal.2 (hasSum_norm_sq_bandCoeff (hab := hab) hb)
    simp only [bandCoeff_add hf ((IsBoundedSymbol.const c).mul hkb), bandCoeff_const_mul] at h
    rwa [Complex.real_smul, intervalIntegral.integral_ofReal, ← Complex.ofReal_mul,
      ← smul_eq_mul (b - a)⁻¹]
  have hint : ∀ c : ℂ, IntervalIntegrable (fun x => ((‖f x + c * k x‖ ^ 2 : ℝ) : ℂ))
      volume a b := by
    intro c
    have hb := hf.add ((IsBoundedSymbol.const c).mul hkb)
    have h := (hb.mul hb.star).intervalIntegrable a b
    refine h.congr fun x _ => ?_
    simp only [Complex.mul_conj', Complex.ofReal_pow]
  have h := ((((hcomb 1).sub (hcomb (-1))).add ((hcomb Complex.I).mul_left Complex.I)).sub
    ((hcomb (-Complex.I)).mul_left Complex.I)).mul_left (4⁻¹ : ℂ)
  have hterm : ∀ n, bandCoeff hab f n * bandCoeff hab g (-n)
      = 4⁻¹ * (((‖bandCoeff hab f n + 1 * bandCoeff hab k n‖ ^ 2 : ℝ) : ℂ)
        - ((‖bandCoeff hab f n + -1 * bandCoeff hab k n‖ ^ 2 : ℝ) : ℂ)
        + Complex.I * ((‖bandCoeff hab f n + Complex.I * bandCoeff hab k n‖ ^ 2 : ℝ) : ℂ)
        - Complex.I * ((‖bandCoeff hab f n + -Complex.I * bandCoeff hab k n‖ ^ 2 : ℝ) : ℂ)) := by
    intro n
    rw [hcoef, mul_conj_eq_polarization]
    simp only [one_mul]
  convert h.congr_fun hterm using 1
  have hfg : (fun x => f x * g x) = fun x => (4⁻¹ : ℂ) * (((‖f x + 1 * k x‖ ^ 2 : ℝ) : ℂ)
      - ((‖f x + -1 * k x‖ ^ 2 : ℝ) : ℂ)
      + Complex.I * ((‖f x + Complex.I * k x‖ ^ 2 : ℝ) : ℂ)
      - Complex.I * ((‖f x + -Complex.I * k x‖ ^ 2 : ℝ) : ℂ)) := by
    funext x
    have h := mul_conj_eq_polarization (f x) (k x)
    simp only [hk, Complex.conj_conj] at h
    simpa only [one_mul] using h
  rw [hfg, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
    intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  · simp only [Complex.real_smul]
    ring
  exacts [hint 1, hint (-1), (hint 1).sub (hint (-1)), (hint _).const_mul _,
    ((hint 1).sub (hint (-1))).add ((hint _).const_mul _), (hint _).const_mul _]

theorem summable_norm_bandCoeff_mul (hf : IsBoundedSymbol f) (hg : IsBoundedSymbol g) :
    Summable fun n => ‖bandCoeff hab f n * bandCoeff hab g (-n)‖ := by
  have h1 := (hasSum_norm_sq_bandCoeff (hab := hab) hf).summable
  have h2 := (Equiv.neg ℤ).summable_iff.2 (hasSum_norm_sq_bandCoeff (hab := hab) hg).summable
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (h1.add h2)
  simp only [Function.comp_apply, Equiv.neg_apply, norm_mul]
  nlinarith [sq_nonneg (‖bandCoeff hab f n‖ - ‖bandCoeff hab g (-n)‖),
    norm_nonneg (bandCoeff hab f n), norm_nonneg (bandCoeff hab g (-n))]

/-! ### Fejér's kernel -/

private theorem card_filter_sub_eq (N : ℕ) (m : ℤ) :
    ((range N ×ˢ range N).filter fun x => (x.1 : ℤ) - x.2 = m).card = N - m.natAbs := by
  rw [← card_range (N - m.natAbs)]
  refine card_nbij' (fun x => min x.1 x.2) (fun k => (k + m.toNat, k + (-m).toNat))
    (fun x hx => ?_) (fun k hk => ?_) (fun x hx => ?_) (fun k _ => ?_)
  · simp only [mem_coe, mem_filter, mem_product, mem_range] at hx ⊢
    omega
  · simp only [mem_coe, mem_filter, mem_product, mem_range] at hk ⊢
    omega
  · simp only [mem_coe, mem_filter, mem_product, mem_range] at hx
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
  · dsimp only
    omega

/-- **Fejér's means**: `(1/N) ∑_{s,t<N} F(s - t) → ∑ₘ F m` for an absolutely summable `F`. -/
theorem tendsto_sum_sub_div {F : ℤ → ℂ} (hF : Summable fun m => ‖F m‖) :
    Tendsto (fun N : ℕ => (∑ s ∈ range N, ∑ t ∈ range N, F (s - t)) / N) atTop
      (𝓝 (∑' m, F m)) := by
  have hcount : ∀ N : ℕ, (∑ s ∈ range N, ∑ t ∈ range N, F (s - t)) / N
      = ∑' m : ℤ, (((N - m.natAbs : ℕ) : ℂ) / N) * F m := by
    intro N
    set I : Finset ℤ := Finset.Ioo (-(N : ℤ)) N with hI
    rw [tsum_eq_sum (s := I) fun m hm => by
      rw [hI, Finset.mem_Ioo] at hm
      rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_div, zero_mul]]
    rw [← sum_product', ← sum_fiberwise_of_maps_to
      (g := fun x : ℕ × ℕ => (x.1 : ℤ) - x.2) (t := I) fun x hx => by
        rw [mem_product, mem_range, mem_range] at hx
        rw [hI, Finset.mem_Ioo]
        omega, sum_div]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, card_filter_sub_eq,
      nsmul_eq_mul]
    ring
  simp only [hcount]
  refine tendsto_tsum_of_dominated_convergence hF (fun m => ?_)
    (Eventually.of_forall fun N m => ?_)
  · have h : Tendsto (fun N : ℕ => ((1 - (m.natAbs : ℝ) / N : ℝ) : ℂ)) atTop (𝓝 1) := by
      have h0 := (tendsto_const_div_atTop_nhds_zero_nat (m.natAbs : ℝ)).const_sub 1
      rw [sub_zero] at h0
      exact_mod_cast (Complex.continuous_ofReal.tendsto 1).comp h0
    have h' : Tendsto (fun N : ℕ => ((N - m.natAbs : ℕ) : ℂ) / N) atTop (𝓝 1) := by
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop m.natAbs] with N hN
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [Nat.cast_sub hN.le]
      push_cast
      field_simp
    simpa using h'.mul_const (F m)
  · rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (div_le_one_of_le₀ (Nat.cast_le.2 (Nat.sub_le _ _)) (Nat.cast_nonneg _))

/-- `(1/N) ∑_{s,t<N} â(s-t) b̂(t-s) → (b - a)⁻¹ ∫ a b`. -/
theorem tendsto_sum_bandCoeff_div (hf : IsBoundedSymbol f) (hg : IsBoundedSymbol g) :
    Tendsto (fun N : ℕ => (∑ s ∈ range N, ∑ t ∈ range N,
        bandCoeff hab f (s - t) * bandCoeff hab g (t - s)) / N) atTop
      (𝓝 ((b - a)⁻¹ • ∫ x in a..b, f x * g x)) := by
  have h := tendsto_sum_sub_div (summable_norm_bandCoeff_mul (hab := hab) hf hg)
  rw [(hasSum_bandCoeff_mul hf hg).tsum_eq] at h
  simpa only [neg_sub] using h

/-! ### Toeplitz matrices -/

/-- The **Toeplitz matrix** `T_N(f)`, with the entries `f̂(s - t)`. -/
noncomputable def toeplitzMatrix (hab : a < b) (f : ℝ → ℂ) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun s t => bandCoeff hab f ((s : ℤ) - t)

theorem isHermitian_toeplitzMatrix {g : ℝ → ℝ} (N : ℕ) :
    (toeplitzMatrix hab (fun x => (g x : ℂ)) N).IsHermitian := by
  ext s t
  rw [conjTranspose_apply, toeplitzMatrix, of_apply, of_apply, ← starRingEnd_apply,
    conj_bandCoeff]
  simp only [Complex.conj_ofReal, neg_sub]

/-- The **quadratic form** of a Toeplitz matrix:
`v† T_N(f) v = (b - a)⁻¹ ∫ f |∑ v_t e_t|²`. -/
theorem star_dotProduct_toeplitzMatrix_mulVec (hf : IsBoundedSymbol f) (N : ℕ) (v : Fin N → ℂ) :
    star v ⬝ᵥ toeplitzMatrix hab f N *ᵥ v
      = (b - a)⁻¹ • ∫ x in a..b,
          f x * ((‖∑ t : Fin N, v t * bandWave a b t x‖ ^ 2 : ℝ) : ℂ) := by
  set F : Fin N → Fin N → ℝ → ℂ := fun s t x =>
    conj (v s) * v t * (bandWave a b (-((s : ℤ) - t)) x * f x) with hF
  have hint : ∀ s t, IntervalIntegrable (F s t) volume a b := fun s t =>
    (((isBoundedSymbol_bandWave a b _).mul hf).intervalIntegrable a b).const_mul _
  have hsum : ∀ x, f x * ((‖∑ t : Fin N, v t * bandWave a b t x‖ ^ 2 : ℝ) : ℂ)
      = ∑ s, ∑ t, F s t x := by
    intro x
    rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    simp only [hF, map_mul, conj_bandWave]
    rw [neg_sub, sub_eq_add_neg (t : ℤ), add_comm (t : ℤ), ← bandWave_mul]
    ring
  have hint' : ∀ s, IntervalIntegrable (fun x => ∑ t, F s t x) volume a b := fun s => by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum univ fun t _ => hint s t
  simp only [hsum]
  rw [intervalIntegral.integral_finsetSum fun s _ => hint' s, smul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [intervalIntegral.integral_finsetSum fun t _ => hint s t, smul_sum]
  simp only [mulVec, dotProduct, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [toeplitzMatrix, of_apply, bandCoeff_eq_integral, hF, intervalIntegral.integral_const_mul,
    Complex.real_smul, Complex.real_smul, Pi.star_apply, ← starRingEnd_apply]
  ring

/-- The eigenvalues of the Toeplitz matrix of a real symbol lie in the range of the symbol. -/
theorem eigenvalues_toeplitzMatrix_mem_Icc {g : ℝ → ℝ} (hg : IsBoundedSymbol g) {l u : ℝ}
    (hl : ∀ x, l ≤ g x) (hu : ∀ x, g x ≤ u) (N : ℕ) (i : Fin N) :
    (isHermitian_toeplitzMatrix (hab := hab) (g := g) N).eigenvalues i ∈ Set.Icc l u := by
  set hT := isHermitian_toeplitzMatrix (hab := hab) (g := g) N
  set v : Fin N → ℂ := ⇑(hT.eigenvectorBasis i)
  set P : ℝ → ℝ := fun x => ‖∑ t : Fin N, v t * bandWave a b t x‖ ^ 2 with hP
  have hv : star v ⬝ᵥ v = 1 := by
    have h1 := hT.eigenvectorBasis.inner_eq_one i
    rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
  have hquad : ∀ r : ℝ → ℝ, IsBoundedSymbol r →
      star v ⬝ᵥ toeplitzMatrix hab (fun x => (r x : ℂ)) N *ᵥ v
        = (((b - a)⁻¹ * ∫ x in a..b, r x * P x : ℝ) : ℂ) := by
    intro r hr
    rw [star_dotProduct_toeplitzMatrix_mulVec hr.ofReal, Complex.real_smul,
      Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
    simp only [Complex.ofReal_mul, hP]
  have hone : toeplitzMatrix hab (fun _ => ((1 : ℝ) : ℂ)) N = 1 := by
    ext s t
    simp only [toeplitzMatrix, of_apply, Complex.ofReal_one, bandCoeff_one, sub_eq_zero,
      Int.natCast_inj, Fin.val_inj]
    exact (Matrix.one_apply).symm
  have hnorm : (b - a)⁻¹ * ∫ x in a..b, P x = 1 := by
    have h := hquad (fun _ => 1) ⟨measurable_const, 1, fun _ => by simp⟩
    rw [hone, one_mulVec, hv] at h
    simp only [one_mul] at h
    exact_mod_cast h.symm
  have heig : hT.eigenvalues i = (b - a)⁻¹ * ∫ x in a..b, g x * P x := by
    have h := hquad g hg
    rw [hT.mulVec_eigenvectorBasis, dotProduct_smul, hv, Complex.real_smul, mul_one] at h
    exact_mod_cast h
  have hPc : Continuous P := by
    rw [hP]
    unfold bandWave
    fun_prop
  have hPi : IntervalIntegrable P volume a b := hPc.intervalIntegrable _ _
  have hgP : IntervalIntegrable (fun x => g x * P x) volume a b := by
    obtain ⟨C, hC⟩ := hg.exists_bound
    refine (hPi.const_mul C).mono_fun'
      (hg.measurable.mul hPc.measurable).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ P x from sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hC x) (sq_nonneg _)
  have hW : 0 ≤ (b - a)⁻¹ := (inv_pos.2 (sub_pos.2 hab)).le
  have hconst : ∀ c : ℝ, (b - a)⁻¹ * ∫ x in a..b, c * P x = c := by
    intro c
    rw [intervalIntegral.integral_const_mul, mul_left_comm, hnorm, mul_one]
  rw [heig]
  constructor
  · conv_lhs => rw [← hconst l]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hab.le
      (hPi.const_mul l) hgP fun x _ => mul_le_mul_of_nonneg_right (hl x) (sq_nonneg _)) hW
  · conv_rhs => rw [← hconst u]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hab.le
      hgP (hPi.const_mul u) fun x _ => mul_le_mul_of_nonneg_right (hu x) (sq_nonneg _)) hW

end PhysicsMath.Mathematics
