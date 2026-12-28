module

public import PhysicsMath.StatisticalMechanics.Canonical.Fluctuation
public import PhysicsMath.StatisticalMechanics.IsingModel.FourPoint
public import PhysicsMath.StatisticalMechanics.IsingModel.Sharpness.Critical

/-!
# The fluctuations of the energy below the critical temperature

The variance of the energy is the sum of the covariances of the pairs of bonds. With free
boundary conditions each of these is at most a sum of two products of two-point functions
(`fourPoint_le`), and below `β_c(d)` the sums of the two-point functions are bounded uniformly in
the volume. Hence the variance of the energy is at most proportional to the number of sites: the
heat capacity per site of every finite region stays bounded on `[0, β₁]` for every `β₁ < β_c(d)`.

The inverse temperature `β` is measured in units of the coupling: it stands for `β J`.

## Physical assumptions
- The nearest-neighbour ferromagnetic Ising model; its Gibbs state is the canonical distribution,
  which follows from the principle of maximum entropy.

## Main results
- `energyVariance_le_of_lt_critical`: `Var E ≤ C |Λ|` for all `β ∈ [0, β₁]` and all regions `Λ`

## Not covered
Boundary conditions other than free ones.
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.IsingModel

open Finset PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.Canonical

variable {d : ℕ} {Λ : Finset (Site d)} {β β₁ χ : ℝ}

/-- A sum over distinct bonds of a function of one of their ends, which vanishes outside `Λ`. -/
private theorem sum_end_le {f : Site d → ℝ} (hf : ∀ z, 0 ≤ f z) (h0 : ∀ z ∉ Λ, f z = 0)
    (s : Finset (Bond d)) {φ : Bond d → Bond d} (hφ : Function.Injective φ) :
    ∑ b ∈ s, f (φ b).1 ≤ d * ∑ z ∈ Λ, f z := by
  calc ∑ b ∈ s, f (φ b).1
      = ∑ p ∈ s.image φ, f p.1 := (sum_image (f := fun p : Bond d => f p.1) hφ.injOn).symm
    _ ≤ ∑ p ∈ s.image φ ∪ Λ ×ˢ univ, f p.1 :=
        sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => hf _
    _ = ∑ p ∈ Λ ×ˢ (univ : Finset (Fin d)), f p.1 := by
        refine (sum_subset subset_union_right fun p _ hp => h0 _ fun h => hp ?_).symm
        exact mem_product.mpr ⟨h, mem_univ _⟩
    _ = d * ∑ z ∈ Λ, f z := by
        rw [sum_product, mul_sum]
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem card_bonds_le (Λ : Finset (Site d)) : (bonds Λ).card ≤ 2 * d * Λ.card := by
  refine (card_union_le _ _).trans ?_
  refine (Nat.add_le_add_left card_image_le _).trans_eq ?_
  rw [card_product, card_univ, Fintype.card_fin]
  ring

/-- The variance of the energy as a sum over pairs of bonds. -/
private theorem energyVariance_free_eq (Λ : Finset (Site d)) (β : ℝ) :
    energyVariance (energy Λ 0 1) (canonical (energy Λ 0 1) β)
      = ∑ b ∈ bonds Λ, ∑ c ∈ bonds Λ,
          (expectation Λ 0 (fun _ => β) (fun σ =>
              spin Λ 0 σ b.1 * spin Λ 0 σ b.head * (spin Λ 0 σ c.1 * spin Λ 0 σ c.head))
            - twoPoint Λ β b.1 b.head * twoPoint Λ β c.1 c.head) := by
  set p := canonical (energy Λ 0 1) β with hp
  set X : Bond d → Config Λ → ℝ := fun b σ => spin Λ 0 σ b.1 * spin Λ 0 σ b.head with hX
  have hmean : ∀ f : Config Λ → ℝ, ∑ σ, p σ * f σ = expectation Λ 0 (fun _ => β) f := by
    intro f
    rw [hp, sum_canonical_energy, mul_one]
  have h1 : ∑ σ, p σ = 1 := sum_canonical _ _
  have hE : ∀ σ, energy Λ 0 1 σ = -∑ b ∈ bonds Λ, X b σ := fun σ => by
    rw [energy, neg_one_mul]
  have hU : meanEnergy (energy Λ 0 1) p = -∑ b ∈ bonds Λ, ∑ σ, p σ * X b σ := by
    simp only [meanEnergy, hE, mul_neg, sum_neg_distrib, mul_sum]
    rw [sum_comm]
  have hcov : ∀ b c : Bond d,
      ∑ σ, p σ * ((X b σ - ∑ τ, p τ * X b τ) * (X c σ - ∑ τ, p τ * X c τ))
        = ∑ σ, p σ * (X b σ * X c σ) - (∑ τ, p τ * X b τ) * ∑ τ, p τ * X c τ := by
    intro b c
    set m := ∑ τ, p τ * X b τ with hm
    set n := ∑ τ, p τ * X c τ with hn
    have hsplit : ∀ σ, p σ * ((X b σ - m) * (X c σ - n))
        = p σ * (X b σ * X c σ) - p σ * X b σ * n - m * (p σ * X c σ) + m * n * p σ :=
      fun σ => by ring
    simp only [hsplit, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ← hm, ← hn, h1]
    ring
  have hsq : ∀ σ, p σ * (energy Λ 0 1 σ - meanEnergy (energy Λ 0 1) p) ^ 2
      = ∑ b ∈ bonds Λ, ∑ c ∈ bonds Λ,
          p σ * ((X b σ - ∑ τ, p τ * X b τ) * (X c σ - ∑ τ, p τ * X c τ)) := by
    intro σ
    have h : energy Λ 0 1 σ - meanEnergy (energy Λ 0 1) p
        = -∑ b ∈ bonds Λ, (X b σ - ∑ τ, p τ * X b τ) := by
      rw [hE, hU, sum_sub_distrib]
      ring
    rw [h, neg_sq, sq, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun b _ => by rw [mul_sum]
  rw [energyVariance]
  simp only [hsq]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [hcov, hmean, hmean, hmean]
  simp only [hX, twoPoint]

/-- The variance of the energy is bounded if the sums of the two-point functions are. -/
private theorem energyVariance_free_le (hβ : 0 ≤ β) (hχ : ∀ x, ∑ z ∈ Λ, twoPoint Λ β x z ≤ χ) :
    energyVariance (energy Λ 0 1) (canonical (energy Λ 0 1) β)
      ≤ 4 * d ^ 2 * χ * Λ.card := by
  have hχ0 : 0 ≤ χ := (sum_nonneg fun z _ => twoPoint_nonneg hβ Λ 0 z).trans (hχ 0)
  have hrow : ∀ b : Bond d, ∑ c ∈ bonds Λ,
      (expectation Λ 0 (fun _ => β) (fun σ =>
          spin Λ 0 σ b.1 * spin Λ 0 σ b.head * (spin Λ 0 σ c.1 * spin Λ 0 σ c.head))
        - twoPoint Λ β b.1 b.head * twoPoint Λ β c.1 c.head) ≤ 2 * d * χ := by
    intro b
    have hsum : ∀ φ : Bond d → Bond d, Function.Injective φ →
        ∑ c ∈ bonds Λ, twoPoint Λ β b.1 (φ c).1 ≤ d * χ := fun φ hφ =>
      (sum_end_le (Λ := Λ) (fun z => twoPoint_nonneg hβ Λ b.1 z)
          (fun z hz => twoPoint_of_notMem_right hz β b.1) _ hφ).trans
        (mul_le_mul_of_nonneg_left (hχ _) (Nat.cast_nonneg _))
    have hhead : Function.Injective fun c : Bond d => ((c.head, c.2) : Bond d) := by
      intro c c' h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      refine Prod.ext ?_ h2
      simp only [Bond.head] at h1 h2
      rw [h2] at h1
      exact add_right_cancel h1
    have hterm : ∀ c ∈ bonds Λ,
        expectation Λ 0 (fun _ => β) (fun σ =>
            spin Λ 0 σ b.1 * spin Λ 0 σ b.head * (spin Λ 0 σ c.1 * spin Λ 0 σ c.head))
          - twoPoint Λ β b.1 b.head * twoPoint Λ β c.1 c.head
          ≤ twoPoint Λ β b.1 c.1 + twoPoint Λ β b.1 c.head := by
      intro c _
      have h := fourPoint_le hβ Λ b.1 b.head c.1 c.head
      have h1 := mul_le_of_le_one_right (twoPoint_nonneg hβ Λ b.1 c.1)
        (twoPoint_le_one hβ Λ b.head c.head)
      have h2 := mul_le_of_le_one_right (twoPoint_nonneg hβ Λ b.1 c.head)
        (twoPoint_le_one hβ Λ b.head c.1)
      linarith
    refine (sum_le_sum hterm).trans ?_
    rw [sum_add_distrib]
    exact (add_le_add (hsum id Function.injective_id) (hsum _ hhead)).trans_eq (by ring)
  rw [energyVariance_free_eq]
  refine (sum_le_card_nsmul _ _ _ fun b _ => hrow b).trans ?_
  have hcard : ((bonds Λ).card : ℝ) ≤ 2 * d * Λ.card := by exact_mod_cast card_bonds_le Λ
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  ring

/-- **The specific heat is bounded below the critical temperature**: for `β₁ < β_c(d)` there is a
`C` with `Var E ≤ C |Λ|` for every finite region `Λ` with free boundary conditions and every
`β ∈ [0, β₁]`. -/
theorem energyVariance_le_of_lt_critical (hd : 2 ≤ d)
    (h : β₁ < criticalInverseTemperature d) :
    ∃ C : ℝ, ∀ (Λ : Finset (Site d)), ∀ β ∈ Set.Icc 0 β₁,
      energyVariance (energy Λ 0 1) (canonical (energy Λ 0 1) β) ≤ C * Λ.card := by
  rcases lt_or_ge β₁ 0 with hneg | hβ₁
  · exact ⟨0, fun _ β hβ => absurd (hβ.1.trans hβ.2) hneg.not_ge⟩
  rw [criticalInverseTemperature_eq_sharpness hd] at h
  obtain ⟨S, h0, hφ⟩ := exists_phi_lt_one_of_lt_sharpness hβ₁ h
  refine ⟨4 * d ^ 2 * (S.card / (1 - phi β₁ S)), fun Λ β hβ => ?_⟩
  exact energyVariance_free_le hβ.1 fun x =>
    (sum_le_sum fun z _ => twoPoint_mono_beta hβ.1 hβ.2 Λ x z).trans
      (sum_twoPoint_le_of_phi_lt_one hβ₁ h0 hφ Λ x)

end PhysicsMath.StatisticalMechanics.IsingModel
