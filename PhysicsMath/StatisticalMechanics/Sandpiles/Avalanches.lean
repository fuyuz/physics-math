module

public import PhysicsMath.StatisticalMechanics.Sandpiles.Stationary

/-!
# The mean avalanche: the formula of Dhar

In the stationary state the mean number of topplings at `y`, after a grain has been added at `x`,
is the entry `G x y` of the inverse of the toppling matrix. So the mean size of the avalanches that
start at `x` is the solution `s` of `Δ s = 1`. Comparison with barrier functions then bounds it.

## Physical assumptions
The rule of toppling of `Toppling.lean`, the random addition of grains of `Stationary.lean` and the
assumption that an avalanche is over before the next grain is added. These are inputs that describe
a model. Averages are taken in the stationary state.

## Main definitions
- `meanTopplings hΔ μ x y`: the mean number of topplings at `y` after a grain is added at `x`

## Main results
- `meanTopplings_uniformRecurrent`: **the formula of Dhar**, `meanTopplings = G x y`
- `sum_mul_sum_odometer`: the mean size of an avalanche is `meanSize Δ x`
- `IsTopplingMatrix.meanSize_le`, `IsTopplingMatrix.le_meanSize`: bounds by barriers
- `IsTopplingMatrix.meanSize_le_inv`: if every toppling loses at least `m` grains, then
  `meanSize Δ x ≤ 1 / m`

## References
- D. Dhar, *Self-organized critical state of sandpile automaton models*, Phys. Rev. Lett. **64**,
  1613 (1990)
- D. Dhar, *Theoretical studies of self-organized criticality*, Physica A **369**, 29 (2006)
-/

@[expose] public section

open Finset Matrix
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.Sandpiles

variable {V : Type*} [Fintype V] [DecidableEq V] {Δ : Matrix V V ℤ} {hΔ : IsTopplingMatrix Δ}
  {p : V → ℝ} {μ : StableConfig Δ → ℝ}

/-- The mean number of topplings at `y` after a grain is added at `x` to a configuration drawn
from `μ`. -/
noncomputable def meanTopplings (Δ : Matrix V V ℤ) (μ : StableConfig Δ → ℝ) (x y : V) : ℝ :=
  ∑ η, μ η * (odometer Δ (η + grains (Pi.single x 1)) y : ℝ)

/-- **The formula of Dhar**: in the stationary state the mean number of topplings at `y` after a
grain is added at `x` is the Green function `G x y`. -/
theorem meanTopplings_uniformRecurrent (x y : V) :
    meanTopplings Δ (uniformRecurrent hΔ) x y = green Δ x y := by
  set R := recurrentConfigs hΔ with hR
  set u : StableConfig Δ → V → ℤ := fun η => odometer Δ (η + grains (Pi.single x 1)) with hu
  have hbij := bijOn_addGrain (hΔ := hΔ) x
  have hsame : ∑ η ∈ R, (addGrain hΔ x η : V → ℤ) = ∑ η ∈ R, (η : V → ℤ) :=
    sum_nbij (addGrain hΔ x) hbij.mapsTo hbij.injOn hbij.surjOn fun _ _ => rfl
  -- the mean heights do not change, so the grain that was added has toppled out
  have hstep : ∀ η : StableConfig Δ, (addGrain hΔ x η : V → ℤ)
      = η + grains (Pi.single x 1) - u η ᵥ* Δ := fun _ => rfl
  have hbal : (∑ η ∈ R, u η) ᵥ* Δ = R.card • grains (Pi.single x 1) := by
    have h := hsame
    rw [sum_congr rfl fun η _ => hstep η, sum_sub_distrib, sum_add_distrib, sum_const,
      add_sub_assoc, add_eq_left, sub_eq_zero] at h
    rw [sum_vecMul, ← h]
  set m : V → ℝ := fun z => meanTopplings Δ (uniformRecurrent hΔ) x z with hm
  have hmR : ∀ z, m z = (R.card : ℝ)⁻¹ * (((∑ η ∈ R, u η) z : ℤ) : ℝ) := fun z => by
    rw [Finset.sum_apply, Int.cast_sum]
    exact sum_uniformRecurrent_mul _
  have hc : (R.card : ℝ) ≠ 0 := by exact_mod_cast recurrentConfigs_nonempty.card_pos.ne'
  have hbalR : m ᵥ* realMatrix Δ = Pi.single x 1 := by
    funext z
    have h := congrArg (fun a : ℤ => (a : ℝ)) (congrFun hbal z)
    simp only [vecMul, dotProduct, Pi.smul_apply, nsmul_eq_mul, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast] at h
    have e : ∑ w, m w * realMatrix Δ w z
        = (R.card : ℝ)⁻¹ * ∑ w, (((∑ η ∈ R, u η) w : ℤ) : ℝ) * (Δ w z : ℝ) := by
      rw [mul_sum]
      exact sum_congr rfl fun w _ => by rw [hmR, realMatrix_apply, mul_assoc]
    have e' : (grains (Pi.single x 1 : V → ℕ) z : ℝ) = (Pi.single x 1 : V → ℝ) z := by
      simp [grains, Pi.single_apply]
    rw [vecMul, dotProduct, e, h, inv_mul_cancel_left₀ hc, e']
  have h := congrArg (fun f => f ᵥ* green Δ) hbalR
  simp only [vecMul_vecMul, hΔ.realMatrix_mul_green, vecMul_one, single_one_vecMul] at h
  exact congrFun h y

/-- The mean size of the avalanches that start at `x`, in the uniform distribution on the
recurrent configurations. -/
theorem sum_uniformRecurrent_mul_sum_odometer (x : V) :
    ∑ η, uniformRecurrent hΔ η * ∑ y, (odometer Δ (η + grains (Pi.single x 1)) y : ℝ)
      = meanSize Δ x := by
  simp only [mul_sum]
  rw [sum_comm, meanSize, mulVec, dotProduct]
  refine sum_congr rfl fun y _ => ?_
  rw [Pi.one_apply, mul_one]
  exact meanTopplings_uniformRecurrent x y

/-- **The mean number of topplings in the stationary state** of the chain in which grains are
added with probabilities `p`. -/
theorem meanTopplings_of_stationary (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1)
    (hμ : IsDistribution μ) (hs : grainStep hΔ p μ = μ) (x y : V) :
    meanTopplings Δ μ x y = green Δ x y := by
  rw [eq_uniformRecurrent hp hp1 hμ hs, meanTopplings_uniformRecurrent]

/-- **The mean size of an avalanche** that starts at `x` is `s x`, where `Δ s = 1`. -/
theorem sum_mul_sum_odometer (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1)
    (hμ : IsDistribution μ) (hs : grainStep hΔ p μ = μ) (x : V) :
    ∑ η, μ η * ∑ y, (odometer Δ (η + grains (Pi.single x 1)) y : ℝ) = meanSize Δ x := by
  rw [eq_uniformRecurrent hp hp1 hμ hs, sum_uniformRecurrent_mul_sum_odometer]

/-! ### Barriers -/

omit [DecidableEq V] in
/-- **Comparison**: `Δ f ≤ Δ g` implies `f ≤ g`. -/
theorem IsTopplingMatrix.le_of_mulVec_le (hΔ : IsTopplingMatrix Δ) {f g : V → ℝ}
    (h : realMatrix Δ *ᵥ f ≤ realMatrix Δ *ᵥ g) : f ≤ g := fun x =>
  sub_nonneg.1 <| hΔ.isChainedDominant.nonneg_of_mulVec_nonneg (f := g - f)
    (fun y => by rw [mulVec_sub]; exact sub_nonneg.2 (h y)) x

theorem IsTopplingMatrix.meanSize_le (hΔ : IsTopplingMatrix Δ) {f : V → ℝ}
    (h : 1 ≤ realMatrix Δ *ᵥ f) : meanSize Δ ≤ f :=
  hΔ.le_of_mulVec_le (hΔ.realMatrix_mulVec_meanSize ▸ h)

theorem IsTopplingMatrix.le_meanSize (hΔ : IsTopplingMatrix Δ) {f : V → ℝ}
    (h : realMatrix Δ *ᵥ f ≤ 1) : f ≤ meanSize Δ :=
  hΔ.le_of_mulVec_le (hΔ.realMatrix_mulVec_meanSize.symm ▸ h)

/-- A barrier for the Green function: `Δ f ≥ δ_y` implies `G x y ≤ f x`. -/
theorem IsTopplingMatrix.green_le (hΔ : IsTopplingMatrix Δ) (y : V) {f : V → ℝ}
    (h : Pi.single y 1 ≤ realMatrix Δ *ᵥ f) (x : V) : green Δ x y ≤ f x := by
  refine hΔ.le_of_mulVec_le (f := fun a => green Δ a y) ?_ x
  refine le_of_eq_of_le (funext fun a => ?_) h
  have e : (realMatrix Δ *ᵥ fun b => green Δ b y) a = (realMatrix Δ * green Δ) a y := by
    simp only [mulVec, dotProduct, Matrix.mul_apply]
  rw [e, hΔ.realMatrix_mul_green, Matrix.one_apply, Pi.single_apply]

/-- **With a loss at every toppling there is no large avalanche**: if every toppling takes at
least `m > 0` grains out of the system, the mean size is at most `1 / m`. -/
theorem IsTopplingMatrix.meanSize_le_inv (hΔ : IsTopplingMatrix Δ) {m : ℝ} (hm : 0 < m)
    (h : ∀ x, m ≤ ∑ y, (Δ x y : ℝ)) (x : V) : meanSize Δ x ≤ m⁻¹ := by
  refine hΔ.meanSize_le (f := fun _ => m⁻¹) (fun a => ?_) x
  have e : (realMatrix Δ *ᵥ fun _ => m⁻¹) a = (∑ y, (Δ a y : ℝ)) * m⁻¹ := by
    simp only [mulVec, dotProduct, realMatrix_apply, sum_mul]
  rw [e, Pi.one_apply, ← mul_inv_cancel₀ hm.ne']
  exact mul_le_mul_of_nonneg_right (h a) (inv_nonneg.2 hm.le)

end PhysicsMath.StatisticalMechanics.Sandpiles
