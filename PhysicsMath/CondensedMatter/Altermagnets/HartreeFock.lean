module

public import PhysicsMath.CondensedMatter.Altermagnets.ExchangeOrder
public import PhysicsMath.CondensedMatter.Altermagnets.TwoSublattices

/-!
# The Hartree–Fock ground state of the two-sublattice model

A repulsion `U` between two electrons on the same site, treated in the Hartree–Fock
approximation, for two electrons per cell of two sites, one of each spin at every momentum. The
state of the spin `s` at `k` is a density matrix of trace one on the two sublattices,
`(1 + n_s(k)·τ)/2` with `|n_s(k)| ≤ 1`, and the energy per cell is

`E[n] = ∑_s ⟨tr (ρ_s h)⟩ + U ∑_sites ⟨ρ↑_ii⟩ ⟨ρ↓_ii⟩`,

with `h = ε₀ + t_x τ_x + t_z τ_z` and `⟨·⟩` the average over the zone. The minimum over all such
states is `2 min_J F(J) + 2⟨ε₀⟩ + U/2`, with `F` of `ExchangeOrder.lean`. The minimizing `J` is
the exchange field of `TwoSublattices.lean`: the state has the sublattice magnetizations
`∓2J/U` of the two spins, and for each spin the lowest band of `h ± J τ_z` is filled.

## Physical assumptions
Inputs: the Hubbard repulsion on a site; the **Hartree–Fock approximation**, which here means
that the energy is minimized over Slater determinants of a collinear state, in which
`⟨n↑ n↓⟩ = ⟨n↑⟩⟨n↓⟩`, translation invariant with a cell of two sites, with one electron of each
spin at each momentum. The average over the zone is a probability measure `μ`. No other order is
compared (ferromagnetic order with a metal, larger cells, spirals).

## Main definitions
- `densityMatrix`, `IsOneBodyState`, `hfEnergy`, `filledState`

## Main results
- `le_hfEnergy`: every state has at least the energy `2F(J) + 2⟨ε₀⟩ + U/2` for some `J`
- `exists_hfEnergy_eq`: the state that attains it, and its sublattice magnetization
- `isLeast_hfEnergy`: **the Hartree–Fock ground state energy is `2 min F + 2⟨ε₀⟩ + U/2`**, if a
  symmetry `R` of the zone has `a ∘ R = a`, `b ∘ R = -b`

## References
- M. Roig, A. Kreisel, Y. Yu, B. M. Andersen, D. F. Agterberg, *Minimal models for altermagnetism*,
  Phys. Rev. B **110**, 144412 (2024)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Altermagnets

open Matrix MeasureTheory Real
open PhysicsMath.Mathematics

variable {K : Type*} [MeasurableSpace K] {μ : Measure K} {ε₀ a b : K → ℝ} {U J : ℝ}

/-! ### States and their energy -/

/-- The density matrix `(1 + n·τ)/2` of one electron on the two sublattices. -/
noncomputable def densityMatrix (n : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ)⁻¹ • (1 + sigmaDot n)

/-- A collinear one-body state: at each momentum and for each spin (`0` up, `1` down) a density
matrix of trace one, given by a vector of length at most one. -/
structure IsOneBodyState (μ : Measure K) (n : Fin 2 → K → Fin 3 → ℝ) : Prop where
  /-- The state depends measurably on the momentum. -/
  measurable : ∀ s i, AEStronglyMeasurable (fun k => n s k i) μ
  /-- The density matrix is positive. -/
  sum_sq_le : ∀ s k, ∑ i, n s k i ^ 2 ≤ 1

/-- The **Hartree–Fock energy** per cell: the kinetic energy of both spins and the repulsion `U`
between the mean densities of the two spins on each of the two sites. -/
noncomputable def hfEnergy (U : ℝ) (μ : Measure K) (ε₀ a b : K → ℝ)
    (n : Fin 2 → K → Fin 3 → ℝ) : ℝ :=
  ∑ s, ∫ k, (densityMatrix (n s k) * sublatticeBlock (ε₀ k) (a k) (b k) 0).trace.re ∂μ
    + U * ∑ i, (∫ k, (densityMatrix (n 0 k) i i).re ∂μ)
      * ∫ k, (densityMatrix (n 1 k) i i).re ∂μ

private theorem re_trace_densityMatrix_mul (n : Fin 3 → ℝ) (e a b : ℝ) :
    (densityMatrix n * sublatticeBlock e a b 0).trace.re = e + (a * n 0 + b * n 2) := by
  rw [densityMatrix, sublatticeBlock_eq_of, sigmaDot_eq_of]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Complex.add_re,
    Complex.mul_re]
  ring

private theorem re_densityMatrix_diag (n : Fin 3 → ℝ) (i : Fin 2) :
    (densityMatrix n i i).re = (1 + (if i = 0 then n 2 else -n 2)) / 2 := by
  rw [densityMatrix, sigmaDot_eq_of]
  fin_cases i <;> simp [Complex.mul_re] <;> ring

private theorem abs_component_le {n : Fin 3 → ℝ} (h : ∑ i, n i ^ 2 ≤ 1) (i : Fin 3) :
    |n i| ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).1
    ((Finset.single_le_sum (fun j _ => sq_nonneg (n j)) (Finset.mem_univ i)).trans h)

variable {n : Fin 2 → K → Fin 3 → ℝ}

private theorem IsOneBodyState.integrable_mul (hn : IsOneBodyState μ n) {f : K → ℝ}
    (hf : Integrable f μ) (s : Fin 2) (i : Fin 3) : Integrable (fun k => f k * n s k i) μ :=
  hf.mul_bdd (c := 1) (hn.measurable s i)
    (ae_of_all _ fun k => abs_component_le (hn.sum_sq_le s k) i)

/-- The energy in terms of the moments `⟨n_z⟩` of the two spins. -/
private theorem hfEnergy_eq [IsProbabilityMeasure μ] (hn : IsOneBodyState μ n)
    (he : Integrable ε₀ μ) (ha : Integrable a μ) (hb : Integrable b μ) :
    hfEnergy U μ ε₀ a b n = 2 * ∫ k, ε₀ k ∂μ
      + (∫ k, (a k * n 0 k 0 + b k * n 0 k 2) ∂μ + ∫ k, (a k * n 1 k 0 + b k * n 1 k 2) ∂μ)
      + U / 2 + U / 2 * ((∫ k, n 0 k 2 ∂μ) * ∫ k, n 1 k 2 ∂μ) := by
  have kin : ∀ s, ∫ k, (densityMatrix (n s k) * sublatticeBlock (ε₀ k) (a k) (b k) 0).trace.re ∂μ
      = ∫ k, ε₀ k ∂μ + ∫ k, (a k * n s k 0 + b k * n s k 2) ∂μ := by
    intro s
    simp only [re_trace_densityMatrix_mul]
    exact integral_add he ((hn.integrable_mul ha s 0).add (hn.integrable_mul hb s 2))
  have hz : ∀ s, Integrable (fun k => n s k 2) μ := fun s => by
    simpa using hn.integrable_mul (integrable_const (1 : ℝ)) s 2
  have dens : ∀ s (i : Fin 2), ∫ k, (densityMatrix (n s k) i i).re ∂μ
      = (1 + (if i = 0 then ∫ k, n s k 2 ∂μ else -∫ k, n s k 2 ∂μ)) / 2 := by
    intro s i
    simp only [re_densityMatrix_diag]
    rw [integral_div]
    split_ifs
    · rw [integral_add (integrable_const _) (hz s), integral_const, probReal_univ, one_smul]
    · rw [integral_add (g := fun k => -n s k 2) (integrable_const _) (hz s).neg, integral_neg,
        integral_const, probReal_univ, one_smul]
  rw [hfEnergy]
  simp only [Fin.sum_univ_two, kin, dens, ↓reduceIte, one_ne_zero]
  ring

omit [MeasurableSpace K] in
private theorem neg_halfGap_le {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1) (J : ℝ) (k : K) :
    -halfGap a b J k ≤ a k * x + (b k + J) * z := by
  refine neg_le_of_abs_le (abs_le_sqrt ?_)
  have h' : x ^ 2 + z ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
  nlinarith [sq_nonneg (a k * z - (b k + J) * x),
    mul_le_mul_of_nonneg_left h' (add_nonneg (sq_nonneg (a k)) (sq_nonneg (b k + J)))]

/-- The variational bound: the energy of the field `J` in a given state. -/
private theorem neg_integral_halfGap_le [IsProbabilityMeasure μ] (hn : IsOneBodyState μ n)
    (ha : Integrable a μ) (hb : Integrable b μ) (s : Fin 2) (J : ℝ) :
    -∫ k, halfGap a b J k ∂μ
      ≤ ∫ k, (a k * n s k 0 + b k * n s k 2) ∂μ + J * ∫ k, n s k 2 ∂μ := by
  have hz : Integrable (fun k => J * n s k 2) μ := by
    simpa using hn.integrable_mul (integrable_const J) s 2
  have hx : Integrable (fun k => a k * n s k 0 + b k * n s k 2) μ :=
    (hn.integrable_mul ha s 0).add (hn.integrable_mul hb s 2)
  rw [← integral_neg, ← integral_const_mul, ← integral_add hx hz]
  refine integral_mono (integrable_halfGap ha hb J).neg (hx.add hz) fun k => ?_
  have h := hn.sum_sq_le s k
  rw [Fin.sum_univ_three] at h
  refine (neg_halfGap_le (a := a) (b := b) h J k).trans_eq ?_
  ring

/-- **Lower bound**: every one-body state has at least the energy `2 F(J) + 2⟨ε₀⟩ + U/2` for
some `J`. -/
theorem le_hfEnergy [IsProbabilityMeasure μ] (hU : 0 < U) (hn : IsOneBodyState μ n)
    (he : Integrable ε₀ μ) (ha : Integrable a μ) (hb : Integrable b μ) :
    2 * orderEnergy U μ a b (U * (∫ k, n 1 k 2 ∂μ - ∫ k, n 0 k 2 ∂μ) / 4)
      + 2 * ∫ k, ε₀ k ∂μ + U / 2 ≤ hfEnergy U μ ε₀ a b n := by
  set m₀ := ∫ k, n 0 k 2 ∂μ with hm₀
  set m₁ := ∫ k, n 1 k 2 ∂μ with hm₁
  set J := U * (m₁ - m₀) / 4 with hJ
  have h0 := neg_integral_halfGap_le hn ha hb 0 J
  have h1 := neg_integral_halfGap_le hn ha hb 1 (-J)
  rw [hfEnergy_eq hn he ha hb, orderEnergy, ← hm₀, ← hm₁]
  rw [← hm₀] at h0
  rw [← hm₁] at h1
  have e : 2 * (J ^ 2 / U) + J * m₀ - J * m₁ + U / 8 * (m₀ + m₁) ^ 2 = U / 2 * (m₀ * m₁) := by
    rw [hJ]
    field_simp
    ring
  linarith [mul_nonneg (div_nonneg hU.le (by norm_num : (0 : ℝ) ≤ 8)) (sq_nonneg (m₀ + m₁))]

/-- The state in which the lower band of `h + s J τ_z` is filled for the spin `s`. -/
noncomputable def filledState (a b : K → ℝ) (J : ℝ) (s : Fin 2) (k : K) : Fin 3 → ℝ :=
  ![-a k / halfGap a b (if s = 0 then J else -J) k, 0,
    -(b k + if s = 0 then J else -J) / halfGap a b (if s = 0 then J else -J) k]

private theorem isOneBodyState_filledState (ha : Integrable a μ) (hb : Integrable b μ)
    [IsFiniteMeasure μ] (J : ℝ) : IsOneBodyState μ (filledState a b J) := by
  constructor
  · intro s i
    have hr := (integrable_halfGap ha hb (if s = 0 then J else -J)).1.aemeasurable
    fin_cases i
    · exact (ha.1.aemeasurable.neg.div hr).aestronglyMeasurable
    · exact aestronglyMeasurable_const
    · exact ((hb.1.aemeasurable.add_const _).neg.div hr).aestronglyMeasurable
  · intro s k
    rw [Fin.sum_univ_three]
    simp only [filledState, cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons]
    rw [zero_pow two_ne_zero, add_zero, div_pow, div_pow, neg_sq, neg_sq, ← add_div, halfGap,
      sq_sqrt (by positivity)]
    exact div_self_le_one _

omit [MeasurableSpace K] in
private theorem filledState_energy (x y : ℝ) :
    x * (-x / √(x ^ 2 + y ^ 2)) + y * (-y / √(x ^ 2 + y ^ 2)) = -√(x ^ 2 + y ^ 2) := by
  have e : x * (-x / √(x ^ 2 + y ^ 2)) + y * (-y / √(x ^ 2 + y ^ 2))
      = -((x ^ 2 + y ^ 2) / √(x ^ 2 + y ^ 2)) := by ring
  rw [e, div_sqrt]

/-- **The minimum is attained**: for a minimizer `J` of `F` the filled lower bands of
`h ± J τ_z` have the energy `2 F(J) + 2⟨ε₀⟩ + U/2`, and the difference of the moments of the two
spins between the sublattices is `⟨n↑_z⟩ - ⟨n↓_z⟩ = -4J/U`, with `⟨n↓_z⟩ = -⟨n↑_z⟩`. Here `R`
is a symmetry of the zone that exchanges the sublattices. -/
theorem exists_hfEnergy_eq [IsProbabilityMeasure μ] (hU : 0 < U) (he : Integrable ε₀ μ)
    (ha : Integrable a μ) (hb : Integrable b μ) (R : K ≃ᵐ K) (hR : MeasurePreserving R μ μ)
    (hRa : ∀ k, a (R k) = a k) (hRb : ∀ k, b (R k) = -b k)
    (hJ : ∀ J', orderEnergy U μ a b J ≤ orderEnergy U μ a b J') :
    ∃ n, IsOneBodyState μ n
      ∧ hfEnergy U μ ε₀ a b n = 2 * orderEnergy U μ a b J + 2 * ∫ k, ε₀ k ∂μ + U / 2
      ∧ ∫ k, n 0 k 2 ∂μ = -(2 * J / U) ∧ ∫ k, n 1 k 2 ∂μ = 2 * J / U := by
  set n := filledState a b J with hn'
  have hn : IsOneBodyState μ n := isOneBodyState_filledState ha hb J
  set m := ∫ k, n 0 k 2 ∂μ with hm
  -- the symmetry: the two spins have opposite moments
  have hm1 : ∫ k, n 1 k 2 ∂μ = -m := by
    have h : ∀ k, n 0 (R k) 2 = -n 1 k 2 := by
      intro k
      have hr : halfGap a b J (R k) = halfGap a b (-J) k := by
        rw [halfGap, halfGap, hRa, hRb]
        ring_nf
      simp only [hn', filledState, cons_val_two, tail_cons, head_cons, ↓reduceIte, one_ne_zero,
        hr, hRb]
      ring
    have i := hR.integral_comp' (f := R) fun k => n 0 k 2
    simp only [h, integral_neg] at i
    rw [hm, ← i, neg_neg]
  set S := ∫ k, (a k * n 0 k 0 + b k * n 0 k 2) ∂μ + ∫ k, (a k * n 1 k 0 + b k * n 1 k 2) ∂μ
    with hS
  set P := ∫ k, halfGap a b J k ∂μ + ∫ k, halfGap a b (-J) k ∂μ with hP
  -- in this state the bound of the field `J` is reached
  have at_J : ∀ s : Fin 2, ∫ k, (a k * n s k 0 + b k * n s k 2) ∂μ
      + (if s = 0 then J else -J) * ∫ k, n s k 2 ∂μ
      = -∫ k, halfGap a b (if s = 0 then J else -J) k ∂μ := by
    intro s
    have hz : Integrable (fun k => (if s = 0 then J else -J) * n s k 2) μ := by
      simpa using hn.integrable_mul (integrable_const (if s = 0 then J else -J)) s 2
    have hx : Integrable (fun k => a k * n s k 0 + b k * n s k 2) μ :=
      (hn.integrable_mul ha s 0).add (hn.integrable_mul hb s 2)
    rw [← integral_const_mul, ← integral_add hx hz, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    have e := filledState_energy (a k) (b k + if s = 0 then J else -J)
    simp only [hn', filledState, cons_val_zero, cons_val_two, tail_cons, head_cons, halfGap]
    rw [← e]
    ring
  have hSP : S + 2 * J * m = -P := by
    have h0 := at_J 0
    have h1 := at_J 1
    simp only [↓reduceIte, one_ne_zero, hm1, ← hm] at h0 h1
    linear_combination h0 + h1
  -- `J` is stationary
  have stat : J = -(U * m / 2) := by
    have h0 := neg_integral_halfGap_le hn ha hb 0 (-(U * m / 2))
    have h1 := neg_integral_halfGap_le hn ha hb 1 (-(-(U * m / 2)))
    rw [hm1] at h1
    rw [← hm] at h0
    have hF := hJ (-(U * m / 2))
    rw [orderEnergy, orderEnergy, ← hP] at hF
    have sq0 : (J + U * m / 2) ^ 2 / U ≤ 0 := by
      have e : (J + U * m / 2) ^ 2 / U
          = J ^ 2 / U - (-(U * m / 2)) ^ 2 / U + J * m + U * m ^ 2 / 2 := by
        field_simp
        ring
      rw [e]
      linarith
    rw [div_le_iff₀ hU, zero_mul] at sq0
    have := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm sq0 (sq_nonneg _))
    linarith
  have hm0 : m = -(2 * J / U) := by
    rw [stat]
    field_simp
  refine ⟨n, hn, ?_, hm0, by rw [hm1, hm0, neg_neg]⟩
  rw [hfEnergy_eq hn he ha hb, ← hS, ← hm, hm1, orderEnergy, ← hP]
  have hS' : S = -P - 2 * J * m := by linear_combination hSP
  rw [hS', hm0]
  field_simp
  ring

/-- **The Hartree–Fock ground state energy** per cell is `2 F(J) + 2⟨ε₀⟩ + U/2` with a minimizer
`J` of `F`. -/
theorem isLeast_hfEnergy [IsProbabilityMeasure μ] (hU : 0 < U) (he : Integrable ε₀ μ)
    (ha : Integrable a μ) (hb : Integrable b μ) (R : K ≃ᵐ K) (hR : MeasurePreserving R μ μ)
    (hRa : ∀ k, a (R k) = a k) (hRb : ∀ k, b (R k) = -b k)
    (hJ : ∀ J', orderEnergy U μ a b J ≤ orderEnergy U μ a b J') :
    IsLeast (hfEnergy U μ ε₀ a b '' {n | IsOneBodyState μ n})
      (2 * orderEnergy U μ a b J + 2 * ∫ k, ε₀ k ∂μ + U / 2) := by
  constructor
  · obtain ⟨n, hn, h, -⟩ := exists_hfEnergy_eq hU he ha hb R hR hRa hRb hJ
    exact ⟨n, hn, h⟩
  · rintro _ ⟨n, hn, rfl⟩
    refine le_trans ?_ (le_hfEnergy hU hn he ha hb)
    gcongr
    exact hJ _

end PhysicsMath.CondensedMatter.Altermagnets
