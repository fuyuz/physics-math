module

public import Mathlib.Data.ZMod.Basic
public import PhysicsMath.Mathematics.CooperativeSource
public import PhysicsMath.StatisticalMechanics.ExclusionProcesses.BoundaryDriven

/-!
# The symmetric exclusion process on a ring: densities and correlations

Particles on the `L` sites of a ring exchange the occupations of neighbouring sites with rate `1`
(for two occupied or two empty sites nothing changes, so a particle jumps to a free neighbour with
rate `1`). For every distribution the densities obey the **discrete diffusion equation**
`ρ'_x = ρ_{x+1} + ρ_{x-1} - 2 ρ_x`, although the particles hinder each other. If the occupations of
two sites are not positively correlated at the start, they never become so, and then the number of
particles in a large region fluctuates little.

## Physical assumptions
Those of `StochasticThermodynamics.Postulates`: a Markov jump process, here given by its master
equation. The exclusion process is a description of a system, not a further assumption.

## Main definitions
- `stirringRates L`, `correlation p x y`

## Main results
- `hasDerivWithinAt_density`: the discrete diffusion equation
- `correlation_nonpos`: **correlations stay nonpositive**
- `variance_le`: `E[(∑ φ_x (η_x - ρ_x))²] ≤ B² L/2` for `|φ| ≤ B`
- `density_productState`, `correlation_productState`: independent initial occupations qualify

## References
- C. Kipnis, C. Landim, *Scaling Limits of Interacting Particle Systems* (1999), Ch. 2 and 4
-/

@[expose] public section

open Finset
open Set (Icc)
open PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.ExclusionProcesses

variable {L : ℕ} [NeZero L]

/-- The exchange of the occupations across the bond `(b, b + 1)`. -/
def stir (b : ZMod L) (η : ZMod L → Bool) : ZMod L → Bool := η ∘ Equiv.swap b (b + 1)

/-- The rates of the symmetric exclusion process on the ring of `L` sites. -/
def stirringRates (L : ℕ) [NeZero L] : (ZMod L → Bool) → (ZMod L → Bool) → ℝ :=
  moveRates stir fun _ _ => 1

theorem isRateMatrix_stirringRates : IsRateMatrix (stirringRates L) :=
  isRateMatrix_moveRates fun _ _ => zero_le_one

/-- The covariance `⟨η_x η_y⟩ - ⟨η_x⟩ ⟨η_y⟩` of the occupations of two sites. -/
def correlation {σ : Type*} [Fintype σ] [DecidableEq σ] (p : (σ → Bool) → ℝ) (x y : σ) : ℝ :=
  meanOf p (fun η => occupation η x * occupation η y) - density p x * density p y

omit [NeZero L] in
private theorem occupation_stir (b x : ZMod L) (η : ZMod L → Bool) :
    occupation (stir b η) x = occupation η (Equiv.swap b (b + 1) x) := by
  simp only [occupation, stir, Function.comp_apply]
  congr

/-- The exchanges move the value at `x` to its two neighbours: the discrete Laplacian. -/
theorem sum_swap_sub (g : ZMod L → ℝ) (x : ZMod L) :
    ∑ b, (g (Equiv.swap b (b + 1) x) - g x) = g (x + 1) + g (x - 1) - 2 * g x := by
  have hterm : ∀ b : ZMod L, g (Equiv.swap b (b + 1) x) - g x
      = (if b = x then g (x + 1) - g x else 0) + if b = x - 1 then g (x - 1) - g x else 0 := by
    intro b
    by_cases h1 : b = x
    · subst h1
      rw [Equiv.swap_apply_left, ite_eq_left rfl]
      split_ifs with h2
      · rw [← h2, sub_self, add_zero]
      · rw [add_zero]
    rw [ite_eq_right h1, zero_add]
    by_cases h2 : b = x - 1
    · rw [ite_eq_left h2, h2, sub_add_cancel, Equiv.swap_apply_right]
    rw [ite_eq_right h2, Equiv.swap_apply_of_ne_of_ne (Ne.symm h1), sub_self]
    exact fun h => h2 (by rw [h, add_sub_cancel_right])
  rw [sum_congr rfl fun b _ => hterm b, sum_add_distrib, sum_ite_eq', sum_ite_eq',
    ite_eq_left (mem_univ _), ite_eq_left (mem_univ _)]
  ring

private theorem meanOf_sum {S κ : Type*} [Fintype S] [Fintype κ] (p : S → ℝ) (g : κ → S → ℝ) :
    meanOf p (fun η => ∑ k, g k η) = ∑ k, meanOf p (g k) := by
  simp only [meanOf, mul_sum]
  exact sum_comm

private theorem meanOf_sub {S : Type*} [Fintype S] (p g h : S → ℝ) :
    meanOf p (fun η => g η - h η) = meanOf p g - meanOf p h := by
  simp only [meanOf, mul_sub, sum_sub_distrib]

variable {p : ℝ → (ZMod L → Bool) → ℝ} {s : Set ℝ} {τ : ℝ}

/-- **The densities obey the discrete diffusion equation.** -/
theorem hasDerivWithinAt_density
    (h : SolvesMasterEquation (fun _ => stirringRates L) p s) {t : ℝ} (ht : t ∈ s) (x : ZMod L) :
    HasDerivWithinAt (fun u => density (p u) x)
      (density (p t) (x + 1) + density (p t) (x - 1) - 2 * density (p t) x) s t := by
  refine (hasDerivWithinAt_meanOf ht h fun η => occupation η x).congr_deriv ?_
  have hg : generatorOn stir (fun _ _ => 1) (fun η => occupation η x)
      = fun η => ∑ b, (occupation η (Equiv.swap b (b + 1) x) - occupation η x) :=
    funext fun η => sum_congr rfl fun b _ => by simp only [one_mul, occupation_stir]
  rw [hg, meanOf_sum, ← sum_swap_sub (density (p t)) x]
  exact sum_congr rfl fun b _ => meanOf_sub _ _ _

/-- The equation of the covariance of two sites: the exchanges move both, and the gradient of the
density is a source. -/
private theorem hasDerivWithinAt_correlation
    (h : SolvesMasterEquation (fun _ => stirringRates L) p s) {t : ℝ} (ht : t ∈ s)
    (x y : ZMod L) :
    HasDerivWithinAt (fun u => correlation (p u) x y)
      (∑ b, (correlation (p t) (Equiv.swap b (b + 1) x) (Equiv.swap b (b + 1) y)
          - correlation (p t) x y
        + (density (p t) (Equiv.swap b (b + 1) x) - density (p t) x)
          * (density (p t) (Equiv.swap b (b + 1) y) - density (p t) y))) s t := by
  have hprod := hasDerivWithinAt_meanOf ht h fun η => occupation η x * occupation η y
  have hx := hasDerivWithinAt_density h ht x
  have hy := hasDerivWithinAt_density h ht y
  refine (hprod.sub (hx.mul hy)).congr_deriv ?_
  have hg : generatorOn stir (fun _ _ => 1) (fun η => occupation η x * occupation η y)
      = fun η => ∑ b, (occupation η (Equiv.swap b (b + 1) x)
          * occupation η (Equiv.swap b (b + 1) y) - occupation η x * occupation η y) :=
    funext fun η => sum_congr rfl fun b _ => by simp only [one_mul, occupation_stir]
  rw [hg, meanOf_sum, ← sum_swap_sub (density (p t)) x, ← sum_swap_sub (density (p t)) y,
    sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [meanOf_sub, correlation, correlation]
  ring

/-- **The covariances of two different sites stay nonpositive** if they are so at the start. -/
theorem correlation_nonpos (h : SolvesMasterEquation (fun _ => stirringRates L) p (Icc 0 τ))
    (h0 : ∀ x y, x ≠ y → correlation (p 0) x y ≤ 0) {t : ℝ} (ht : t ∈ Icc 0 τ) {x y : ZMod L}
    (hxy : x ≠ y) : correlation (p t) x y ≤ 0 := by
  set act : ZMod L → {z : ZMod L × ZMod L // z.1 ≠ z.2} → {z : ZMod L × ZMod L // z.1 ≠ z.2} :=
    fun b z => ⟨(Equiv.swap b (b + 1) z.1.1, Equiv.swap b (b + 1) z.1.2),
      (Equiv.swap b (b + 1)).injective.ne z.2⟩ with hact
  set K : {z : ZMod L × ZMod L // z.1 ≠ z.2} → {z : ZMod L × ZMod L // z.1 ≠ z.2} → ℝ :=
    fun z z' => ∑ b, ((if act b z = z' then 1 else 0) - if z = z' then 1 else 0) with hK
  set src : ℝ → {z : ZMod L × ZMod L // z.1 ≠ z.2} → ℝ := fun t z =>
    -∑ b, (density (p t) (Equiv.swap b (b + 1) z.1.1) - density (p t) z.1.1)
      * (density (p t) (Equiv.swap b (b + 1) z.1.2) - density (p t) z.1.2) with hsrc
  have hKq : ∀ (z) (q : {z : ZMod L × ZMod L // z.1 ≠ z.2} → ℝ),
      ∑ z', K z z' * q z' = ∑ b, (q (act b z) - q z) := by
    intro z q
    simp only [hK, sum_mul, sub_mul, ite_mul, one_mul, zero_mul]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => by
      rw [sum_sub_distrib, sum_ite_eq, sum_ite_eq, ite_eq_left (mem_univ _),
        ite_eq_left (mem_univ _)]
  have hcont : ∀ x, ContinuousOn (fun t => density (p t) x) (Icc 0 τ) := fun x t ht =>
    (hasDerivWithinAt_density h ht x).continuousWithinAt
  have key := nonneg_of_cooperative_source (K := K) (s := src)
    (q := fun t z => -correlation (p t) z.1.1 z.1.2) (τ := τ) (fun z z' hzz => ?_)
    (fun z => ?_) (fun t _ z => ?_) (fun t ht z => ?_) (fun z => ?_) t ht ⟨(x, y), hxy⟩
  · exact neg_nonneg.1 key
  · refine sum_nonneg fun b _ => ?_
    rw [ite_eq_right hzz, sub_zero]
    split_ifs <;> norm_num
  · exact (continuousOn_finsetSum _ fun b _ =>
      ((hcont _).sub (hcont _)).mul ((hcont _).sub (hcont _))).neg
  · refine neg_nonneg.2 (sum_nonpos fun b _ => ?_)
    obtain ⟨⟨u, v⟩, huv⟩ := z
    dsimp only at huv ⊢
    by_cases hu : Equiv.swap b (b + 1) u = u
    · rw [hu, sub_self, zero_mul]
    by_cases hv : Equiv.swap b (b + 1) v = v
    · rw [hv, sub_self, mul_zero]
    have hu' := (Equiv.swap_apply_ne_self_iff.1 hu).2
    have hv' := (Equiv.swap_apply_ne_self_iff.1 hv).2
    have huv' : Equiv.swap b (b + 1) u = v ∧ Equiv.swap b (b + 1) v = u := by
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      exacts [absurd rfl huv, ⟨Equiv.swap_apply_left _ _, Equiv.swap_apply_right _ _⟩,
        ⟨Equiv.swap_apply_right _ _, Equiv.swap_apply_left _ _⟩, absurd rfl huv]
    rw [huv'.1, huv'.2]
    have := mul_self_nonneg (density (p t) v - density (p t) u)
    linarith
  · refine (hasDerivWithinAt_correlation h ht z.1.1 z.1.2).neg.congr_deriv ?_
    rw [hKq z fun z => -correlation (p t) z.1.1 z.1.2]
    simp only [hsrc, hact, ← sum_neg_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun b _ => by ring
  · exact neg_nonneg.2 (h0 _ _ z.2)

/-! ### Fluctuations -/

/-- **The fluctuations of a weighted particle number** in a distribution without positive
correlations: `E[(∑ φ_x (η_x - ρ_x))²] ≤ B² L/2` for `|φ| ≤ B`. -/
theorem variance_le {σ : Type*} [Fintype σ] [DecidableEq σ] {p : (σ → Bool) → ℝ}
    (hp : IsDistribution p) (hc : ∀ x y, x ≠ y → correlation p x y ≤ 0) {φ : σ → ℝ} {B : ℝ}
    (hφ : ∀ x, |φ x| ≤ B) :
    meanOf p (fun η => (∑ x, φ x * (occupation η x - density p x)) ^ 2)
      ≤ B ^ 2 * Fintype.card σ / 2 := by
  have hexp : ∀ ψ : σ → ℝ, meanOf p (fun η => (∑ x, ψ x * (occupation η x - density p x)) ^ 2)
      = ∑ x, ∑ y, ψ x * ψ y * correlation p x y := by
    intro ψ
    have hpair : ∀ x y, ∑ η, p η * ((occupation η x - density p x)
        * (occupation η y - density p y)) = correlation p x y := by
      intro x y
      have h1 : ∀ η, p η * ((occupation η x - density p x) * (occupation η y - density p y))
          = p η * (occupation η x * occupation η y) - density p y * (p η * occupation η x)
            - density p x * (p η * occupation η y) + density p x * density p y * p η :=
        fun η => by ring
      rw [sum_congr rfl fun η _ => h1 η]
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hp.sum_eq_one, correlation,
        density, meanOf]
      ring
    have h1 : ∀ η, p η * (∑ x, ψ x * (occupation η x - density p x)) ^ 2
        = ∑ x, ∑ y, ψ x * ψ y * (p η * ((occupation η x - density p x)
          * (occupation η y - density p y))) := fun η => by
      rw [sq, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by ring
    rw [meanOf, sum_congr rfl fun η _ => h1 η, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by rw [← mul_sum, hpair]
  have hdiag : ∀ x, correlation p x x = density p x * (1 - density p x) := by
    intro x
    have h : (fun η : σ → Bool => occupation η x * occupation η x) = fun η => occupation η x :=
      funext fun η => by
        unfold occupation
        split_ifs <;> norm_num
    rw [correlation, h, density]
    ring
  have hle : ∀ x, density p x * (1 - density p x) ≤ 1 / 4 := fun x => by
    nlinarith [sq_nonneg (density p x - 1 / 2)]
  set V := ∑ x, density p x * (1 - density p x) with hV
  have hVle : V ≤ Fintype.card σ / 4 := by
    refine (sum_le_sum fun x _ => hle x).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div]
  have hsplit : ∀ ψ : σ → ℝ, ∑ x, ∑ y, ψ x * ψ y * correlation p x y
      = ∑ x, ψ x ^ 2 * (density p x * (1 - density p x))
        + ∑ x, ∑ y ∈ univ.erase x, ψ x * ψ y * correlation p x y := fun ψ => by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← add_sum_erase univ _ (mem_univ x), hdiag, sq]
  set N := ∑ x, ∑ y ∈ univ.erase x, correlation p x y with hN
  have hNle : -N ≤ V := by
    have h0 : 0 ≤ meanOf p (fun η => (∑ x, (1 : ℝ) * (occupation η x - density p x)) ^ 2) :=
      sum_nonneg fun η _ => mul_nonneg (hp.nonneg η) (sq_nonneg _)
    rw [hexp fun _ => 1, hsplit fun _ => 1] at h0
    simp only [one_pow, one_mul, mul_one, ← hV, ← hN] at h0
    linarith
  have hB : ∀ x y, φ x * φ y * correlation p x y ≤ B ^ 2 * -correlation p x y ∨ x = y := by
    intro x y
    rcases eq_or_ne x y with h | h
    · exact Or.inr h
    refine Or.inl ?_
    have h1 : |φ x * φ y| ≤ B ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul (hφ x) (hφ y) (abs_nonneg _) ((abs_nonneg _).trans (hφ x))
    have h2 := mul_le_mul_of_nonpos_right (neg_le_of_abs_le h1) (hc x y h)
    linarith
  rw [hexp, hsplit]
  have h1 : ∑ x, φ x ^ 2 * (density p x * (1 - density p x)) ≤ B ^ 2 * V := by
    rw [hV, mul_sum]
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
      (sq_le_sq' (neg_le_of_abs_le (hφ x)) (le_of_abs_le (hφ x))) ?_
    have := hc
    rw [← hdiag]
    have h0 : 0 ≤ meanOf p (fun η => (occupation η x - density p x) ^ 2) :=
      sum_nonneg fun η _ => mul_nonneg (hp.nonneg η) (sq_nonneg _)
    have h2 := hexp fun y => if y = x then 1 else 0
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, mul_ite, mul_one,
      mul_zero] at h2
    rwa [h2] at h0
  have h2 : ∑ x, ∑ y ∈ univ.erase x, φ x * φ y * correlation p x y ≤ B ^ 2 * -N := by
    rw [hN, ← sum_neg_distrib, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_neg_distrib, mul_sum]
    exact sum_le_sum fun y hy => (hB x y).resolve_right (ne_of_mem_erase hy).symm
  have h3 := mul_le_mul_of_nonneg_left hNle (sq_nonneg B)
  have h4 := mul_le_mul_of_nonneg_left hVle (sq_nonneg B)
  linarith

/-! ### Independent occupations -/

private theorem meanOf_productState_prod {σ : Type*} [Fintype σ] [DecidableEq σ] (ρ : σ → ℝ)
    (s : Finset σ) :
    meanOf (productState ρ) (fun η => ∏ i ∈ s, occupation η i) = ∏ i ∈ s, ρ i := by
  have h : ∀ η : σ → Bool, productState ρ η * ∏ i ∈ s, occupation η i
      = ∏ i, (if η i then ρ i else 1 - ρ i)
          * (if i ∈ s then (if η i then 1 else 0) else 1) := fun η => by
    rw [prod_mul_distrib, productState, prod_ite_mem, univ_inter]
    simp only [occupation]
  rw [meanOf, sum_congr rfl fun η _ => h η, ← Fintype.prod_sum fun i (b : Bool) =>
    (if b then ρ i else 1 - ρ i) * (if i ∈ s then (if b then 1 else 0) else 1),
    ← univ_inter s, ← prod_ite_mem]
  refine prod_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false, univ_inter]
  split_ifs <;> ring

/-- In a product state the density is the probability of occupation. -/
theorem density_productState {σ : Type*} [Fintype σ] [DecidableEq σ] (ρ : σ → ℝ) (x : σ) :
    density (productState ρ) x = ρ x := by
  have h := meanOf_productState_prod ρ {x}
  simpa only [prod_singleton, density] using h

/-- In a product state different sites are uncorrelated. -/
theorem correlation_productState {σ : Type*} [Fintype σ] [DecidableEq σ] (ρ : σ → ℝ) {x y : σ}
    (hxy : x ≠ y) : correlation (productState ρ) x y = 0 := by
  have h := meanOf_productState_prod ρ {x, y}
  simp only [prod_pair hxy] at h
  rw [correlation, h, density_productState, density_productState, sub_self]

end PhysicsMath.StatisticalMechanics.ExclusionProcesses
