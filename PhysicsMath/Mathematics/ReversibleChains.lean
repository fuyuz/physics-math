module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Reversible Markov chains on finite sets: Dirichlet form, spectral gap and relaxation

For rates `r i j ≥ 0` that are reversible for the weights `π > 0` (`π i r i j = π j r j i`) the
generator `L f i = ∑ j, r i j (f j - f i)` is symmetric in `ℓ²(π)`, with the Dirichlet form
`D(f) = ½ ∑ i j, π i r i j (f j - f i)²`. The spectral gap is the best constant in Poincaré's
inequality `γ Var f ≤ D(f)`. Along the solutions of `u' = L u` the variance decays at least like
`e^{-2γt}`, and the correlation `⟨u 0, u t⟩` is at least `‖u 0‖² e^{-t D(u 0) / ‖u 0‖²}`: a function
with a small Dirichlet form is forgotten slowly. Pure mathematics; no physical assumption is used.

## Main definitions
- `chainGenerator`, `chainDirichletForm`, `weightedMean`, `weightedVariance`, `spectralGap`

## Main results
- `spectralGap_mul_variance_le`, `spectralGap_le_div`, `le_spectralGap`
- `chainDirichletForm_indicator`: the Dirichlet form of a set is the flux out of it
- `weightedVariance_le_exp`
- `chainDirichletForm_le_mul_sum_sq`, `exp_mul_le_correlation`
-/

@[expose] public section

open Set

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι] {r : ι → ι → ℝ} {π : ι → ℝ}

/-- The generator `L f i = ∑ j, r i j (f j - f i)` of the chain with the rates `r`. -/
def chainGenerator (r : ι → ι → ℝ) (f : ι → ℝ) (i : ι) : ℝ := ∑ j, r i j * (f j - f i)

/-- The mean `∑ i, π i f i`. -/
def weightedMean (π f : ι → ℝ) : ℝ := ∑ i, π i * f i

/-- The variance `∑ i, π i (f i - mean)²`. -/
def weightedVariance (π f : ι → ℝ) : ℝ := ∑ i, π i * (f i - weightedMean π f) ^ 2

/-- The Dirichlet form `½ ∑ i j, π i r i j (f j - f i)²`. -/
noncomputable def chainDirichletForm (r : ι → ι → ℝ) (π f : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, π i * r i j * (f j - f i) ^ 2) / 2

/-- **The spectral gap**: the best constant in Poincaré's inequality `γ Var f ≤ D(f)`. -/
noncomputable def spectralGap (r : ι → ι → ℝ) (π : ι → ℝ) : ℝ :=
  sSup {γ | ∀ f, γ * weightedVariance π f ≤ chainDirichletForm r π f}

theorem weightedVariance_nonneg (hπ : ∀ i, 0 ≤ π i) (f : ι → ℝ) : 0 ≤ weightedVariance π f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hπ i) (sq_nonneg _)

theorem chainDirichletForm_nonneg (hπ : ∀ i, 0 ≤ π i) (hr : ∀ i j, i ≠ j → 0 ≤ r i j)
    (f : ι → ℝ) : 0 ≤ chainDirichletForm r π f := by
  refine div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_) zero_le_two
  by_cases h : i = j
  · simp [h]
  · exact mul_nonneg (mul_nonneg (hπ i) (hr i j h)) (sq_nonneg _)

/-- The variance is the mean of the square minus the square of the mean. -/
theorem weightedVariance_eq (h1 : ∑ i, π i = 1) (f : ι → ℝ) :
    weightedVariance π f = (∑ i, π i * f i ^ 2) - weightedMean π f ^ 2 := by
  unfold weightedVariance
  have h : ∀ i, π i * (f i - weightedMean π f) ^ 2 = π i * f i ^ 2
      - 2 * weightedMean π f * (π i * f i) + weightedMean π f ^ 2 * π i := fun i => by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]
  unfold weightedMean
  ring

section SpectralGap

variable (hπ : ∀ i, 0 ≤ π i) (hr : ∀ i j, i ≠ j → 0 ≤ r i j)
include hπ hr

private theorem zero_mem_gapSet :
    (0 : ℝ) ∈ {γ | ∀ f, γ * weightedVariance π f ≤ chainDirichletForm r π f} := fun f => by
  rw [zero_mul]
  exact chainDirichletForm_nonneg hπ hr f

/-- The spectral gap is at most the Rayleigh quotient of any function that is not constant. -/
theorem spectralGap_le_div {f : ι → ℝ} (hf : 0 < weightedVariance π f) :
    spectralGap r π ≤ chainDirichletForm r π f / weightedVariance π f :=
  csSup_le ⟨0, zero_mem_gapSet hπ hr⟩ fun _ hγ => (le_div_iff₀ hf).2 (hγ f)

/-- **Poincaré's inequality with the spectral gap.** -/
theorem spectralGap_mul_variance_le (f : ι → ℝ) :
    spectralGap r π * weightedVariance π f ≤ chainDirichletForm r π f := by
  rcases (weightedVariance_nonneg hπ f).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact chainDirichletForm_nonneg hπ hr f
  · exact (le_div_iff₀ h).1 (spectralGap_le_div hπ hr h)

omit hπ hr in
/-- A constant in Poincaré's inequality is a lower bound of the spectral gap, if there is a
function that is not constant. -/
theorem le_spectralGap {γ : ℝ}
    (hγ : ∀ f, γ * weightedVariance π f ≤ chainDirichletForm r π f)
    (hf : ∃ f : ι → ℝ, 0 < weightedVariance π f) : γ ≤ spectralGap r π := by
  obtain ⟨f, hf⟩ := hf
  exact le_csSup ⟨chainDirichletForm r π f / weightedVariance π f,
    fun _ h => (le_div_iff₀ hf).2 (h f)⟩ hγ

end SpectralGap

/-- The variance of the indicator of a set of probability `P` is `P (1 - P)`. -/
theorem weightedVariance_indicator [DecidableEq ι] (h1 : ∑ i, π i = 1) (B : Finset ι) :
    weightedVariance π (fun i => if i ∈ B then 1 else 0)
      = (∑ i ∈ B, π i) * (1 - ∑ i ∈ B, π i) := by
  have hm : weightedMean π (fun i => if i ∈ B then 1 else 0) = ∑ i ∈ B, π i := by
    simp [weightedMean, Finset.sum_ite_mem]
  have hs : ∑ i, π i * (if i ∈ B then (1 : ℝ) else 0) ^ 2 = ∑ i ∈ B, π i := by
    simp [Finset.sum_ite_mem]
  rw [weightedVariance_eq h1, hm, hs]
  ring

/-! ### The generator of a reversible chain -/

section Reversible

variable (hrev : ∀ i j, π i * r i j = π j * r j i)
include hrev

/-- The Dirichlet form of the indicator of a set is the flux of probability out of it. -/
theorem chainDirichletForm_indicator [DecidableEq ι] (B : Finset ι) :
    chainDirichletForm r π (fun i => if i ∈ B then 1 else 0)
      = ∑ i ∈ B, ∑ j ∈ Bᶜ, π i * r i j := by
  have h : ∀ i j, π i * r i j * ((if j ∈ B then (1 : ℝ) else 0) - if i ∈ B then 1 else 0) ^ 2
      = (if i ∈ B then (if j ∈ Bᶜ then π i * r i j else 0) else 0)
        + (if j ∈ B then (if i ∈ Bᶜ then π j * r j i else 0) else 0) := fun i j => by
    by_cases hi : i ∈ B <;> by_cases hj : j ∈ B <;> simp [hi, hj, hrev j i]
  have h2 : ∑ i, ∑ j, (if i ∈ B then (if j ∈ Bᶜ then π i * r i j else 0) else 0)
      = ∑ i ∈ B, ∑ j ∈ Bᶜ, π i * r i j := by
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_mem,
      Finset.univ_inter]
  rw [chainDirichletForm]
  simp only [h, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j ∈ B then (if i ∈ Bᶜ then π j * r j i else 0) else 0),
    h2]
  ring

/-- **Summation by parts**: `⟨f, L g⟩ = -½ ∑ π r (f j - f i)(g j - g i)`. -/
theorem sum_mul_chainGenerator (f g : ι → ℝ) :
    ∑ i, π i * f i * chainGenerator r g i
      = -(∑ i, ∑ j, π i * r i j * ((f j - f i) * (g j - g i))) / 2 := by
  have h1 : ∑ i, π i * f i * chainGenerator r g i
      = ∑ i, ∑ j, π i * r i j * (f i * (g j - g i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [chainGenerator, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, π i * r i j * (f i * (g j - g i))
      = -∑ i, ∑ j, π i * r i j * (f j * (g j - g i)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hrev j i]
    ring
  have h3 : ∑ i, ∑ j, π i * r i j * ((f j - f i) * (g j - g i))
      = (∑ i, ∑ j, π i * r i j * (f j * (g j - g i)))
        - ∑ i, ∑ j, π i * r i j * (f i * (g j - g i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h3, h2]
  ring

theorem sum_mul_chainGenerator_self (f : ι → ℝ) :
    ∑ i, π i * f i * chainGenerator r f i = -chainDirichletForm r π f := by
  rw [sum_mul_chainGenerator hrev, chainDirichletForm, neg_div]
  simp only [sq]

theorem sum_mul_chainGenerator_comm (f g : ι → ℝ) :
    ∑ i, π i * f i * chainGenerator r g i = ∑ i, π i * g i * chainGenerator r f i := by
  rw [sum_mul_chainGenerator hrev, sum_mul_chainGenerator hrev]
  simp only [mul_comm (f _ - f _)]

/-- Adding to a function a multiple of an eigenfunction `L f = -l f` that is orthogonal to it
adds the parts of the two to the Dirichlet form. -/
theorem chainDirichletForm_add_mul_eigenfunction {f g : ι → ℝ} {l : ℝ}
    (hf : ∀ i, chainGenerator r f i = -(l * f i)) (horth : ∑ i, π i * f i * g i = 0) (a : ℝ) :
    chainDirichletForm r π (fun j => g j + a * f j)
      = chainDirichletForm r π g + a ^ 2 * (l * ∑ i, π i * f i ^ 2) := by
  have hL : ∀ i, chainGenerator r (fun j => g j + a * f j) i
      = chainGenerator r g i - a * (l * f i) := fun i => by
    rw [show a * (l * f i) = -(a * chainGenerator r f i) by rw [hf]; ring, sub_neg_eq_add,
      chainGenerator, chainGenerator, chainGenerator, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hcross : ∑ i, π i * f i * chainGenerator r g i = 0 := by
    rw [sum_mul_chainGenerator_comm hrev]
    have e : ∀ i, π i * g i * chainGenerator r f i = -l * (π i * f i * g i) := fun i => by
      rw [hf]
      ring
    simp only [e, ← Finset.mul_sum, horth, mul_zero]
  have e : ∀ i, π i * (g i + a * f i) * chainGenerator r (fun j => g j + a * f j) i
      = π i * g i * chainGenerator r g i + a * (π i * f i * chainGenerator r g i)
        - a * l * (π i * f i * g i) - a ^ 2 * l * (π i * f i ^ 2) := fun i => by
    rw [hL]
    ring
  have h := sum_mul_chainGenerator_self hrev (fun j => g j + a * f j)
  rw [Finset.sum_congr rfl fun i _ => e i] at h
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, horth,
    mul_zero, add_zero, sub_zero, sum_mul_chainGenerator_self hrev g] at h
  linear_combination h

/-- The mean of `L f` vanishes. -/
theorem sum_mul_chainGenerator_one (f : ι → ℝ) : ∑ i, π i * chainGenerator r f i = 0 := by
  have h := sum_mul_chainGenerator hrev (fun _ => 1) f
  simpa using h

end Reversible

/-- The Dirichlet form is bounded by the square of the norm in `ℓ²(π)`. -/
theorem chainDirichletForm_le_mul_sum_sq (hrev : ∀ i j, π i * r i j = π j * r j i)
    (hπ : ∀ i, 0 ≤ π i) (f : ι → ℝ) :
    chainDirichletForm r π f ≤ 2 * (∑ i, ∑ j, |r i j|) * ∑ i, π i * f i * f i := by
  set C : ℝ := ∑ i, ∑ j, |r i j| with hC
  have hC0 : ∀ i, ∑ j, |r i j| ≤ C := fun i => by
    rw [hC]
    exact Finset.single_le_sum (f := fun i => ∑ j, |r i j|)
      (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have hterm : ∀ i j, π i * r i j * (f j - f i) ^ 2
      ≤ 2 * (π i * |r i j| * f i ^ 2) + 2 * (π j * |r j i| * f j ^ 2) := fun i j => by
    have h1 : π i * r i j * (f j - f i) ^ 2 ≤ π i * |r i j| * (2 * f i ^ 2 + 2 * f j ^ 2) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self _) (hπ i)) ?_
        (sq_nonneg _) (mul_nonneg (hπ i) (abs_nonneg _))
      nlinarith [sq_nonneg (f i + f j)]
    have h2 : π i * |r i j| = π j * |r j i| := by
      have := congrArg abs (hrev i j)
      rwa [abs_mul, abs_mul, abs_of_nonneg (hπ i), abs_of_nonneg (hπ j)] at this
    calc _ ≤ π i * |r i j| * (2 * f i ^ 2 + 2 * f j ^ 2) := h1
      _ = 2 * (π i * |r i j| * f i ^ 2) + 2 * (π i * |r i j| * f j ^ 2) := by ring
      _ = _ := by rw [h2]
  have hsum : ∑ i, ∑ j, π i * |r i j| * f i ^ 2 ≤ C * ∑ i, π i * f i * f i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    calc π i * (∑ j, |r i j|) * f i ^ 2 ≤ π i * C * f i ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC0 i) (hπ i)) (sq_nonneg _)
      _ = C * (π i * f i * f i) := by ring
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hterm i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [Finset.sum_comm (f := fun i j => π j * |r j i| * f j ^ 2)] at h
  unfold chainDirichletForm
  linarith

/-! ### Solutions of `u' = L u` -/

section Evolution

variable {u : ℝ → ι → ℝ}
  (hrev : ∀ i j, π i * r i j = π j * r j i)
  (hu : ∀ t, 0 ≤ t → ∀ i, HasDerivWithinAt (fun s => u s i) (chainGenerator r (u t) i) (Ici 0) t)
include hu

private theorem hasDerivWithinAt_generator {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    HasDerivWithinAt (fun s => chainGenerator r (u s) i)
      (chainGenerator r (chainGenerator r (u t)) i) (Ici 0) t :=
  HasDerivWithinAt.fun_sum fun j _ => ((hu t ht j).sub (hu t ht i)).const_mul _

private theorem hasDerivWithinAt_sum_mul {v : ℝ → ι → ℝ} {v' : ι → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hv : ∀ i, HasDerivWithinAt (fun s => v s i) (v' i) (Ici 0) t) :
    HasDerivWithinAt (fun s => ∑ i, π i * u s i * v s i)
      (∑ i, (π i * chainGenerator r (u t) i * v t i + π i * u t i * v' i)) (Ici 0) t :=
  HasDerivWithinAt.fun_sum fun i _ => ((hu t ht i).const_mul (π i)).mul (hv i)

include hrev

/-- `d/dt ‖u‖² = -2 D(u)`. -/
private theorem hasDerivWithinAt_norm {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => ∑ i, π i * u s i * u s i)
      (-2 * chainDirichletForm r π (u t)) (Ici 0) t := by
  refine (hasDerivWithinAt_sum_mul (π := π) hu ht (hu t ht)).congr_deriv ?_
  rw [Finset.sum_add_distrib]
  have h : ∑ i, π i * chainGenerator r (u t) i * u t i
      = ∑ i, π i * u t i * chainGenerator r (u t) i :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [h, sum_mul_chainGenerator_self hrev]
  ring

/-- The mean is conserved. -/
theorem weightedMean_eq_of_evolution {t : ℝ} (ht : 0 ≤ t) :
    weightedMean π (u t) = weightedMean π (u 0) := by
  have hd : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => weightedMean π (u s)) 0 (Ici 0) s := by
    intro s hs
    refine (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
      (hu s hs i).const_mul (π i)).congr_deriv ?_
    exact sum_mul_chainGenerator_one hrev _
  refine constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun s hs => ((hd s hs.1).continuousWithinAt).mono Icc_subset_Ici_self)
    (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.2 hs.1)) t ⟨ht, le_rfl⟩

/-- **Decay of the variance**: with Poincaré's inequality with the constant `γ`, the variance of a
solution of `u' = L u` decays at least like `e^{-2γt}`. -/
theorem weightedVariance_le_exp (h1 : ∑ i, π i = 1) {γ : ℝ}
    (hγ : ∀ f, γ * weightedVariance π f ≤ chainDirichletForm r π f) {t : ℝ} (ht : 0 ≤ t) :
    weightedVariance π (u t) ≤ Real.exp (-2 * γ * t) * weightedVariance π (u 0) := by
  have hV : ∀ s, 0 ≤ s → weightedVariance π (u s)
      = (∑ i, π i * u s i * u s i) - weightedMean π (u 0) ^ 2 := fun s hs => by
    rw [weightedVariance_eq h1, weightedMean_eq_of_evolution hrev hu hs]
    simp only [sq, mul_assoc]
  have hd : ∀ s, 0 ≤ s → HasDerivWithinAt
      (fun s => Real.exp (2 * γ * s) * ((∑ i, π i * u s i * u s i) - weightedMean π (u 0) ^ 2))
      (Real.exp (2 * γ * s) * (2 * γ * weightedVariance π (u s)
        - 2 * chainDirichletForm r π (u s))) (Ici 0) s := by
    intro s hs
    have he : HasDerivWithinAt (fun s => Real.exp (2 * γ * s))
        (Real.exp (2 * γ * s) * (2 * γ)) (Ici 0) s := by
      simpa using (((hasDerivAt_id s).const_mul (2 * γ)).exp).hasDerivWithinAt
    refine (he.mul ((hasDerivWithinAt_norm hrev hu hs).sub_const _)).congr_deriv ?_
    rw [hV s hs]
    ring
  have hanti : AntitoneOn
      (fun s => Real.exp (2 * γ * s) * ((∑ i, π i * u s i * u s i) - weightedMean π (u 0) ^ 2))
      (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s hs => (hd s hs).continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).mono interior_subset) fun s _ => ?_
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hγ (u s)])
  have h := hanti self_mem_Ici (mem_Ici.2 ht) ht
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  rw [← hV t ht, ← hV 0 le_rfl] at h
  have he : Real.exp (-2 * γ * t) * Real.exp (2 * γ * t) = 1 := by
    rw [← Real.exp_add]
    simp
  calc weightedVariance π (u t)
      = Real.exp (-2 * γ * t) * (Real.exp (2 * γ * t) * weightedVariance π (u t)) := by
        rw [← mul_assoc, he, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

/-- `⟨u 0, u t⟩ = ‖u (t / 2)‖²`, by the symmetry of the generator. -/
private theorem correlation_eq {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, π i * u 0 i * u t i = ∑ i, π i * u (t / 2) i * u (t / 2) i := by
  have hd : ∀ s ∈ Icc 0 (t / 2), HasDerivWithinAt
      (fun s => ∑ i, π i * u s i * u (t - s) i) 0 (Icc 0 (t / 2)) s := by
    intro s hs
    have hts : 0 ≤ t - s := by linarith [hs.2]
    have hv : ∀ i, HasDerivWithinAt (fun s => u (t - s) i)
        (-chainGenerator r (u (t - s)) i) (Icc 0 (t / 2)) s := fun i => by
      have hsub : HasDerivWithinAt (fun s => t - s) (-1) (Icc 0 (t / 2)) s :=
        ((hasDerivAt_id s).const_sub t).hasDerivWithinAt
      have hmaps : MapsTo (fun s => t - s) (Icc 0 (t / 2)) (Ici 0) := fun x hx =>
        mem_Ici.2 (by linarith [hx.2])
      exact ((hu _ hts i).comp s hsub hmaps).congr_deriv (by ring)
    refine (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
      (((hu s hs.1 i).mono Icc_subset_Ici_self).const_mul (π i)).mul (hv i)).congr_deriv ?_
    have h : ∑ i, π i * u (t - s) i * chainGenerator r (u s) i
        = ∑ i, π i * chainGenerator r (u s) i * u (t - s) i :=
      Finset.sum_congr rfl fun i _ => by ring
    have h' := sum_mul_chainGenerator_comm hrev (u s) (u (t - s))
    rw [h] at h'
    rw [Finset.sum_add_distrib]
    simp only [mul_neg, Finset.sum_neg_distrib]
    rw [h', add_neg_cancel]
  have h := constant_of_has_deriv_right_zero (a := 0) (b := t / 2)
    (f := fun s => ∑ i, π i * u s i * u (t - s) i)
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)) (t / 2) ⟨by linarith, le_rfl⟩
  simp only [sub_zero, sub_half] at h
  exact h.symm

/-- **A function with a small Dirichlet form is forgotten slowly**: along the solutions of
`u' = L u`, `⟨u 0, u t⟩ ≥ ‖u 0‖² e^{-t D(u 0) / ‖u 0‖²}`. -/
theorem exp_mul_le_correlation (hπ : ∀ i, 0 ≤ π i)
    (h0 : 0 < ∑ i, π i * u 0 i * u 0 i) {t : ℝ} (ht : 0 ≤ t) :
    (∑ i, π i * u 0 i * u 0 i)
        * Real.exp (-(chainDirichletForm r π (u 0) / ∑ i, π i * u 0 i * u 0 i) * t)
      ≤ ∑ i, π i * u 0 i * u t i := by
  set g : ℝ → ℝ := fun s => ∑ i, π i * u s i * u s i with hg
  set D : ℝ → ℝ := fun s => chainDirichletForm r π (u s) with hD
  set w : ℝ → ℝ := fun s => ∑ i, π i * chainGenerator r (u s) i * chainGenerator r (u s) i
    with hw
  have hgd : ∀ s, 0 ≤ s → HasDerivWithinAt g (-2 * D s) (Ici 0) s := fun s hs =>
    hasDerivWithinAt_norm hrev hu hs
  -- `D' = -‖L u‖² · 2`
  have hDd : ∀ s, 0 ≤ s → HasDerivWithinAt D (-2 * w s) (Ici 0) s := by
    intro s hs
    have h : ∀ x, 0 ≤ x → D x = -∑ i, π i * u x i * chainGenerator r (u x) i := fun x _ => by
      rw [hD, sum_mul_chainGenerator_self hrev, neg_neg]
    refine HasDerivWithinAt.congr_of_mem ?_ h (mem_Ici.2 hs)
    refine ((hasDerivWithinAt_sum_mul (π := π) hu hs
      (hasDerivWithinAt_generator hu hs)).neg).congr_deriv ?_
    rw [Finset.sum_add_distrib, sum_mul_chainGenerator_comm hrev (u s)]
    simp only [hw]
    ring
  -- `g` stays positive
  set C : ℝ := ∑ i, ∑ j, |r i j| with hC
  have hDg : ∀ s, D s ≤ 2 * C * g s := fun s =>
    chainDirichletForm_le_mul_sum_sq hrev hπ (u s)
  have hgpos : ∀ s, 0 ≤ s → 0 < g s := by
    intro s hs
    have hd : ∀ x, 0 ≤ x → HasDerivWithinAt (fun x => Real.exp (4 * C * x) * g x)
        (Real.exp (4 * C * x) * (4 * C * g x - 2 * D x)) (Ici 0) x := fun x hx => by
      have he : HasDerivWithinAt (fun x => Real.exp (4 * C * x))
          (Real.exp (4 * C * x) * (4 * C)) (Ici 0) x := by
        simpa using (((hasDerivAt_id x).const_mul (4 * C)).exp).hasDerivWithinAt
      exact (he.mul (hgd x hx)).congr_deriv (by ring)
    have hmono : MonotoneOn (fun x => Real.exp (4 * C * x) * g x) (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun x hx => (hd x hx).continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
        fun x _ => mul_nonneg (Real.exp_pos _).le (by linarith [hDg x])
    have h := hmono self_mem_Ici (mem_Ici.2 hs) hs
    simp only [mul_zero, Real.exp_zero, one_mul] at h
    exact pos_of_mul_pos_right (h0.trans_le h) (Real.exp_pos _).le
  -- `log g` is convex: `D / g` decreases
  have hCS : ∀ s, D s ^ 2 ≤ g s * w s := by
    intro s
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun i => π i * u s i * chainGenerator r (u s) i)
      (f := fun i => π i * u s i * u s i)
      (g := fun i => π i * chainGenerator r (u s) i * chainGenerator r (u s) i)
      (fun i _ => by
        rw [mul_assoc]
        exact mul_nonneg (hπ i) (mul_self_nonneg _))
      (fun i _ => by
        rw [mul_assoc]
        exact mul_nonneg (hπ i) (mul_self_nonneg _))
      (fun i _ => le_of_eq (by ring))
    rw [sum_mul_chainGenerator_self hrev, neg_sq] at h
    exact h
  have hQ : AntitoneOn (fun s => D s / g s) (Ici 0) := by
    have hd : ∀ x, 0 ≤ x → HasDerivWithinAt (fun s => D s / g s)
        ((-2 * w x * g x - D x * (-2 * D x)) / g x ^ 2) (Ici 0) x := fun x hx =>
      (hDd x hx).div (hgd x hx) (hgpos x hx).ne'
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun x hx => (hd x hx).continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
      fun x _ => div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    nlinarith [hCS x]
  set Λ : ℝ := D 0 / g 0 with hΛ
  have hmono : MonotoneOn (fun s => Real.exp (2 * Λ * s) * g s) (Ici 0) := by
    have hd : ∀ x, 0 ≤ x → HasDerivWithinAt (fun x => Real.exp (2 * Λ * x) * g x)
        (Real.exp (2 * Λ * x) * (2 * Λ * g x - 2 * D x)) (Ici 0) x := fun x hx => by
      have he : HasDerivWithinAt (fun x => Real.exp (2 * Λ * x))
          (Real.exp (2 * Λ * x) * (2 * Λ)) (Ici 0) x := by
        simpa using (((hasDerivAt_id x).const_mul (2 * Λ)).exp).hasDerivWithinAt
      exact (he.mul (hgd x hx)).congr_deriv (by ring)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx => (hd x hx).continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
      fun x hx => mul_nonneg (Real.exp_pos _).le ?_
    have hx0 : (0 : ℝ) ≤ x := interior_subset (s := Ici (0 : ℝ)) hx
    have h := hQ self_mem_Ici (mem_Ici.2 hx0) hx0
    rw [div_le_iff₀ (hgpos x hx0)] at h
    linarith
  have h := hmono self_mem_Ici (mem_Ici.2 (show 0 ≤ t / 2 by linarith)) (by linarith)
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  rw [correlation_eq hrev hu ht]
  have he : Real.exp (-Λ * t) * Real.exp (2 * Λ * (t / 2)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]
    congr 1
    ring
  calc g 0 * Real.exp (-Λ * t)
      ≤ (Real.exp (2 * Λ * (t / 2)) * g (t / 2)) * Real.exp (-Λ * t) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = g (t / 2) := by
        rw [mul_comm, ← mul_assoc, he, one_mul]

end Evolution

end PhysicsMath.Mathematics
