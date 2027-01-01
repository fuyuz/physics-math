module

public import PhysicsMath.Mathematics.BandPolynomial

/-!
# Variation of polynomials with real bands

A band polynomial `p` (`BandPolynomial.lean`) is changed along a path `p + ε f + ε² g`. The class is
left only if a value of `p` at a critical point enters `(-2, 2)`. A complex zero of `p - c` moves
along a path that is known to the second order.

`IsSlowestZero` describes a zero `μ` of `p - c` in the closed upper half-plane for which
`Re (u μ)` has the smallest value in the whole class. For such a zero there is no path that
decreases `Re (u μ)` (`IsSlowestZero.not_descent`).

Pure mathematics; no physical assumption is used.

## Main definitions
- `IsSlowestZero n c b u p μ`

## Main results
- `eventually_isBandPolynomial`: **which paths stay in the class**
- `exists_expansion`: the expansion of `p + ε f + ε² g` at `x + ε y + ε² z`
- `IsSlowestZero.not_descent`: **there is no path to a smaller `Re (u μ)`**
-/

@[expose] public section

open Filter Finset Polynomial
open scoped Topology

namespace PhysicsMath.Mathematics

variable {n m : ℕ} {c b : ℝ} {p : ℝ[X]}

/-- Ordered points with a point before and a point after all of them. -/
theorem strictMono_cons_snoc {ξ : Fin m → ℝ} (h : StrictMono ξ) {s t : ℝ} (hs : ∀ i, s < ξ i)
    (ht : ∀ i, ξ i < t) (hst : s < t) :
    StrictMono (Fin.cons s (Fin.snoc ξ t : Fin (m + 1) → ℝ) : Fin (m + 2) → ℝ) := by
  refine Fin.strictMono_cons.2 ⟨fun j => ?_, fun i j => ?_⟩
  · induction j using Fin.lastCases with
    | last => rwa [Fin.snoc_last]
    | cast j =>
      rw [Fin.snoc_castSucc]
      exact hs j
  · induction i using Fin.lastCases with
    | last => exact fun hj => absurd hj (Fin.le_last j).not_gt
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_castSucc, Fin.snoc_last]
        exact fun _ => ht i
      | cast j =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact fun hij => h (Fin.castSucc_lt_castSucc_iff.1 hij)

/-- **Which paths stay in the class**: it is enough that the values at (or near) the old critical
points stay outside `(-2, 2)`. -/
theorem eventually_isBandPolynomial (h : IsBandPolynomial n c b p) (hc : 2 < c) {ξ : Fin m → ℝ}
    {a t : ℝ} (hξ : HasCriticalPoints p ξ a t) {f g : ℝ[X]} (hf : f.natDegree ≤ m + 1)
    (hg : g.natDegree ≤ m + 1) (hf0 : f.eval 0 = 0) (hg0 : g.eval 0 = 0)
    (hf1 : f.derivative.eval 0 = 0) (hg1 : g.derivative.eval 0 = 0) (e : Fin m → ℝ)
    (he : ∀ i : Fin m, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      2 ≤ (-1) ^ ((i : ℕ) + 1) * (p + C ε * f + C (ε ^ 2) * g).eval (ξ i + ε * e i)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsBandPolynomial n c b (p + C ε * f + C (ε ^ 2) * g) := by
  have hlim : ∀ {φ : ℝ → ℝ}, Continuous φ → Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)) := fun hφ =>
    hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, i < j → ξ i + ε * e i < ξ j + ε * e j := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i < j
    · refine ((hlim (φ := fun ε => ξ i + ε * e i) (by fun_prop)).eventually_lt
        (hlim (φ := fun ε => ξ j + ε * e j) (by fun_prop)) ?_).mono fun ε h _ => h
      simpa using hξ.strictMono hij
    · exact Eventually.of_forall fun _ h => absurd h hij
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, 0 < ξ i + ε * e i := eventually_all.2 fun i =>
    (hlim (φ := fun ε => ξ i + ε * e i) (by fun_prop)).eventually_const_lt
      (by simpa using hξ.pos i)
  have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ξ i + ε * e i < t := eventually_all.2 fun i =>
    (hlim (φ := fun ε => ξ i + ε * e i) (by fun_prop)).eventually_lt_const
      (by simpa using hξ.lt_last i)
  have h4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      2 < (-1) ^ (m + 1) * (p + C ε * f + C (ε ^ 2) * g).eval t := by
    have h5 := hlim (φ := fun ε => (-1) ^ (m + 1) * (p.eval t + ε * f.eval t + ε ^ 2 * g.eval t))
      (by fun_prop)
    refine (h5.eventually_const_lt (by simpa using hξ.two_lt_last)).mono fun ε h => ?_
    simpa using h
  filter_upwards [h1, h2, h3, h4, eventually_all.2 he] with ε h1 h2 h3 h4 he
  have hd : (p + C ε * f + C (ε ^ 2) * g).natDegree ≤ m + 1 :=
    natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le hξ.natDegree_eq.le
      ((natDegree_C_mul_le _ _).trans hf)) ((natDegree_C_mul_le _ _).trans hg)
  have e0 : (p + C ε * f + C (ε ^ 2) * g).eval 0 = c := by simp [h.eval_zero, hf0, hg0]
  refine isBandPolynomial_of_alternating hd (hξ.natDegree_eq ▸ h.natDegree_le) hc e0
    (by simp [h.eval_derivative_zero, hf1, hg0, hg1])
    (strictMono_cons_snoc (fun i j => h1 i j) h2 h3 hξ.last_pos) (Fin.cons_zero _ _) fun i => ?_
  refine Fin.cases ?_ (fun i => Fin.lastCases ?_ (fun i => ?_) i) i
  · rw [Fin.cons_zero, e0]
    simpa using hc.le
  · rw [Fin.cons_succ, Fin.snoc_last, Fin.val_succ, Fin.val_last]
    exact h4.le
  · rw [Fin.cons_succ, Fin.snoc_castSucc, Fin.val_succ, Fin.val_castSucc]
    exact he i

/-- **The expansion along a path**: `p + ε f + ε² g` at `x + ε y + ε² z`; the remainder is `ε³`
times a polynomial. -/
theorem exists_expansion {K : Type*} [Field K] [CharZero K] (p f g : K[X]) (x y z : K) :
    ∃ G : K[X], ∀ ε, p.eval (x + (ε * y + ε ^ 2 * z)) + ε * f.eval (x + (ε * y + ε ^ 2 * z))
        + ε ^ 2 * g.eval (x + (ε * y + ε ^ 2 * z))
      = p.eval x + ε * (p.derivative.eval x * y + f.eval x)
        + ε ^ 2 * (p.derivative.eval x * z + p.derivative.derivative.eval x / 2 * y ^ 2
          + f.derivative.eval x * y + g.eval x) + ε ^ 3 * G.eval ε := by
  obtain ⟨P, hP⟩ := exists_taylor_three p x
  obtain ⟨F, hF⟩ := exists_taylor_three f x
  obtain ⟨G, hG⟩ := exists_taylor_three g x
  set S : K[X] := C y + X * C z with hS
  refine ⟨C (p.derivative.derivative.eval x / 2) * (C (2 * y * z) + X * C (z ^ 2))
    + S ^ 3 * P.comp (X * S) + C (f.derivative.eval x * z)
    + C (f.derivative.derivative.eval x / 2) * S ^ 2 + X * S ^ 3 * F.comp (X * S)
    + C (g.derivative.eval x) * S + X * C (g.derivative.derivative.eval x / 2) * S ^ 2
    + X ^ 2 * S ^ 3 * G.comp (X * S), fun ε => ?_⟩
  have e : ε * y + ε ^ 2 * z = ε * (y + ε * z) := by ring
  rw [hP, hF, hG, e]
  simp only [hS, eval_add, eval_mul, eval_pow, eval_comp, eval_C, eval_X]
  ring

/-- A zero `μ` of `p - c` in the closed upper half-plane, a double one if it is real, such that no
zero of the same kind in the whole class has a smaller `Re (u μ)`. -/
structure IsSlowestZero (n : ℕ) (c b : ℝ) (u : ℂ) (p : ℝ[X]) (μ : ℂ) : Prop where
  isBandPolynomial : IsBandPolynomial n c b p
  im_nonneg : 0 ≤ μ.im
  aeval_eq : aeval μ p = c
  aeval_derivative : μ.im = 0 → aeval μ p.derivative = 0
  le : ∀ (q : ℝ[X]) (z : ℂ), IsBandPolynomial n c b q → 0 < z.im → aeval z q = c →
    (u * μ).re ≤ (u * z).re

/-- **There is no path to a smaller `Re (u μ)`.** Here `Z ε` is an approximate zero of `P ε - c`; by
`exists_root_near` there is a true zero close to it. In the applications `l = 0`, except if two
complex zeros come from a double zero on the real axis. -/
theorem IsSlowestZero.not_descent {u μ : ℂ} (h : IsSlowestZero n c b u p μ) {P : ℝ → ℝ[X]}
    {Z E D : ℝ → ℂ} {ρ ι : ℝ → ℝ} {j l : ℕ} (hlj : l ≤ j)
    (hP : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsBandPolynomial n c b (P ε))
    (hE : ∀ ε, aeval (Z ε) (P ε) - c = (ε : ℂ) ^ (l + j + 1) * E ε)
    (hD : ∀ ε, aeval (Z ε) (P ε).derivative = (ε : ℂ) ^ l * D ε)
    (hρ : ∀ ε, (u * Z ε).re = (u * μ).re + ε ^ j * ρ ε) (hι : ∀ ε, (Z ε).im = ε ^ l * ι ε)
    (cE : Continuous E) (cD : Continuous D) (cρ : Continuous ρ) (cι : Continuous ι)
    (hD0 : D 0 ≠ 0) (hρ0 : ρ 0 < 0) (hι0 : 0 < ι 0) : False := by
  set κ : ℝ → ℝ := fun ε => ε * (n * ‖E ε‖ / ‖D ε‖) with hκ
  have cκ : ContinuousAt κ 0 := continuousAt_id.mul ((continuousAt_const.mul
    cE.norm.continuousAt).div cD.norm.continuousAt (norm_ne_zero_iff.2 hD0))
  have hκ0 : κ 0 = 0 := zero_mul _
  have hlim : ∀ {φ : ℝ → ℝ}, ContinuousAt φ 0 → Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)) := fun hφ =>
    hφ.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ι ε - κ ε :=
    (hlim (cι.continuousAt.sub cκ)).eventually_const_lt (by simpa [hκ0] using hι0)
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ρ ε + ‖u‖ * κ ε < 0 :=
    (hlim (cρ.continuousAt.add (continuousAt_const.mul cκ))).eventually_lt_const
      (by simpa [hκ0] using hρ0)
  have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ‖D ε‖ :=
    (hlim cD.norm.continuousAt).eventually_const_lt (norm_pos_iff.2 hD0)
  have h4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 :=
    (hlim continuousAt_id).eventually_le_const one_pos
  obtain ⟨ε, h1, h2, h3, h4, hP, hε⟩ := (h1.and (h2.and (h3.and (h4.and (hP.and
    eventually_mem_nhdsWithin))))).exists
  have hε0 : 0 < ε := hε
  have hnorm : ∀ k : ℕ, ‖(ε : ℂ) ^ k‖ = ε ^ k := fun k => by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hε0.le]
  set F : ℂ[X] := (P ε - C c).map (algebraMap ℝ ℂ) with hF
  have e1 : ∀ z, F.eval z = aeval z (P ε) - c := fun z => by
    rw [hF, eval_map_algebraMap]
    simp
  have e2 : F.derivative.eval (Z ε) = aeval (Z ε) (P ε).derivative := by
    rw [hF, derivative_map, eval_map_algebraMap]
    simp
  have hdeg : F.natDegree ≤ n := natDegree_map_le.trans (by
    rw [natDegree_sub_C]
    exact hP.natDegree_le)
  have hpos : 0 < ε ^ l := pow_pos hε0 l
  obtain ⟨r, hr0, hr⟩ := exists_root_near hdeg (w := Z ε) (by
    rw [e2, hD, ← norm_ne_zero_iff, norm_mul, hnorm]
    exact (mul_pos hpos h3).ne')
  rw [e1, e2, hE, hD, norm_mul, norm_mul, hnorm, hnorm] at hr
  have h5 : ‖r - Z ε‖ ≤ ε ^ j * κ ε := by
    have h6 : κ ε * ‖D ε‖ = ε * (n * ‖E ε‖) := by
      rw [hκ]
      field_simp
    refine le_of_mul_le_mul_right ?_ (mul_pos hpos h3)
    calc ‖r - Z ε‖ * (ε ^ l * ‖D ε‖) ≤ n * (ε ^ (l + j + 1) * ‖E ε‖) := hr
      _ = ε ^ j * ε ^ l * (ε * (n * ‖E ε‖)) := by ring
      _ = ε ^ j * κ ε * (ε ^ l * ‖D ε‖) := by rw [← h6]; ring
  have hκε : 0 ≤ κ ε := mul_nonneg hε0.le (by positivity)
  have h6 : 0 < r.im := by
    have h7 := (abs_le.1 ((Complex.abs_im_le_norm _).trans h5)).1
    have h8 : ε ^ j * κ ε ≤ ε ^ l * κ ε :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hε0.le h4 hlj) hκε
    have h9 := mul_pos hpos h1
    rw [Complex.sub_im, hι] at h7
    linarith
  have h7 := h.le _ r hP h6 (by
    rw [e1, sub_eq_zero] at hr0
    exact hr0)
  have h8 : (u * r).re ≤ (u * Z ε).re + ‖u‖ * (ε ^ j * κ ε) := by
    have h9 := (Complex.re_le_norm (u * (r - Z ε))).trans_eq (norm_mul _ _)
    have h10 := mul_le_mul_of_nonneg_left h5 (norm_nonneg u)
    rw [mul_sub, Complex.sub_re] at h9
    linarith
  rw [hρ] at h8
  have h9 : 0 ≤ ε ^ j * (ρ ε + ‖u‖ * κ ε) := by linarith
  exact h9.not_gt (mul_neg_of_pos_of_neg (pow_pos hε0 j) h2)

end PhysicsMath.Mathematics
