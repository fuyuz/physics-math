module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PhysicsMath.Mathematics.PerronFrobenius
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Stationary

/-!
# The tilted generator of a counted current and its Perron root

Every jump `i → j` of a jump process adds `h i j` to a counter. The **tilted generator** has the
entries `r i j e^{h i j}` off the diagonal and minus the exit rates on it, and `scgf r h` is its
largest real eigenvalue. `GeneratingFunction.lean` proves that this is the scaled cumulant
generating function `lim (1/t) log E[e^{J_t}]` of the counter. For a current with the increments `d`
take `h = λ d`; for several currents `h = ∑ λ_k d_k`.

## Physical assumptions
Those of `StochasticThermodynamics.Postulates`: a Markov jump process with rates that do not depend
on time. This file only studies the matrix.

## Main definitions
- `tiltedGenerator r h`, `scgf r h`, `meanIncrement r q d = ∑ q i r i j d i j`

## Main results
- `convexOn_scgf`, `scgf_zero`
- `mul_meanIncrement_le_scgf`: `λ J̄ ≤ e(λ)`, where `J̄` is the stationary current
- `hasDerivAt_scgf`: `e'(0) = J̄`

## References
- J. L. Lebowitz, H. Spohn, *A Gallavotti–Cohen-type symmetry in the large deviation functional for
  stochastic dynamics*, J. Stat. Phys. **95**, 333 (1999)
-/

@[expose] public section

open Real Finset Matrix Filter Asymptotics
open PhysicsMath.Mathematics.PerronFrobenius
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.CurrentFluctuations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r h d : ι → ι → ℝ}

/-- The **tilted generator** of the counter with the increments `h`. -/
noncomputable def tiltedGenerator (r h : ι → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j =>
    if i = j then -∑ k, (if i = k then 0 else r i k) else r i j * exp (h i j)

/-- The **scaled cumulant generating function**: the Perron root of the tilted generator. -/
noncomputable def scgf (r h : ι → ι → ℝ) : ℝ := perronRoot (tiltedGenerator r h)

/-- The mean increment of the counter per unit time in the distribution `q`,
`∑ q i r i j d i j` over the jumps. -/
def meanIncrement (r : ι → ι → ℝ) (q : ι → ℝ) (d : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, flux r q i j * d i j

theorem tiltedGenerator_of_ne {i j : ι} (hij : i ≠ j) :
    tiltedGenerator r h i j = r i j * exp (h i j) := ite_eq_right hij

theorem tiltedGenerator_self (i : ι) :
    tiltedGenerator r h i i = -∑ k, (if i = k then 0 else r i k) := ite_eq_left rfl

/-- The tilted generator of irreducible rates is irreducible. -/
theorem isIrreducibleMetzler_tiltedGenerator (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    (h : ι → ι → ℝ) : IsIrreducibleMetzler (tiltedGenerator r h) where
  offDiag_nonneg i j hij := by
    rw [tiltedGenerator_of_ne hij]
    exact mul_nonneg (hr i j hij) (exp_pos _).le
  connected i j := by
    refine (hirr i j).lift id fun a b hab => ⟨hab.1, ?_⟩
    exact (tiltedGenerator_of_ne (r := r) (h := h) hab.1).symm ▸ mul_pos hab.2 (exp_pos _)

/-- The tilted generator applied to a positive function `e^u`. -/
theorem tiltedGenerator_mulVec_exp (r h : ι → ι → ℝ) (u : ι → ℝ) (i : ι) :
    (tiltedGenerator r h *ᵥ fun j => exp (u j)) i
      = (∑ j, (if i = j then 0 else r i j) * (exp (h i j + u j - u i) - 1)) * exp (u i) := by
  have hentry : ∀ j, tiltedGenerator r h i j * exp (u j)
      = (if i = j then 0 else r i j) * exp (h i j + u j - u i) * exp (u i)
        - if i = j then (∑ k, if i = k then 0 else r i k) * exp (u i) else 0 := by
    intro j
    rcases eq_or_ne i j with rfl | hij
    · rw [tiltedGenerator_self, ite_eq_left rfl, ite_eq_left rfl]
      ring
    · rw [tiltedGenerator_of_ne hij, ite_eq_right hij, ite_eq_right hij, sub_zero, mul_assoc,
      mul_assoc,
        ← exp_add, ← exp_add, sub_add_cancel]
  simp only [mulVec, dotProduct, hentry, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true,
    mul_sub, mul_one, sum_mul, sub_mul]

/-- The positive eigenvector of the tilted generator. -/
theorem exists_pos_eigenvector_tiltedGenerator [Nonempty ι] (hr : IsRateMatrix r)
    (hirr : IsIrreducible r) (h : ι → ι → ℝ) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ tiltedGenerator r h *ᵥ v = scgf r h • v :=
  exists_pos_eigenvector (isIrreducibleMetzler_tiltedGenerator hr hirr h)

/-- With the eigenvector `e^u` the eigenvalue equation reads
`∑ j, r i j (e^{h i j + u j - u i} - 1) = e(h)`. -/
private theorem exists_eigen_exp [Nonempty ι] (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    (h : ι → ι → ℝ) : ∃ u : ι → ℝ, ∀ i,
      ∑ j, (if i = j then 0 else r i j) * (exp (h i j + u j - u i) - 1) = scgf r h := by
  obtain ⟨v, hv, hev⟩ := exists_pos_eigenvector_tiltedGenerator hr hirr h
  refine ⟨fun i => log (v i), fun i => ?_⟩
  have hexp : (fun j => exp (log (v j))) = v := funext fun j => exp_log (hv j)
  have h1 := tiltedGenerator_mulVec_exp r h (fun i => log (v i)) i
  rw [hexp, hev, Pi.smul_apply, smul_eq_mul, exp_log (hv i)] at h1
  exact (mul_right_cancel₀ (hv i).ne' h1).symm

/-- A function `u` bounds the Perron root from above. -/
theorem scgf_le [Nonempty ι] (hr : IsRateMatrix r) (hirr : IsIrreducible r) {c : ℝ} (u : ι → ℝ)
    (hu : ∀ i, ∑ j, (if i = j then 0 else r i j) * (exp (h i j + u j - u i) - 1) ≤ c) :
    scgf r h ≤ c := by
  refine perronRoot_le (isIrreducibleMetzler_tiltedGenerator hr hirr h) (v := fun j => exp (u j))
    (fun j => exp_pos _) fun i => ?_
  rw [tiltedGenerator_mulVec_exp]
  exact mul_le_mul_of_nonneg_right (hu i) (exp_pos _).le

omit [Fintype ι] in
private theorem rate_nonneg (hr : IsRateMatrix r) (i j : ι) : 0 ≤ if i = j then 0 else r i j := by
  split_ifs with hij
  exacts [le_rfl, hr i j hij]

/-- Without tilt the Perron root vanishes: probability is conserved. -/
theorem scgf_zero [Nonempty ι] (hr : IsRateMatrix r) (hirr : IsIrreducible r) :
    scgf r 0 = 0 := by
  refine (eq_perronRoot (isIrreducibleMetzler_tiltedGenerator hr hirr 0)
    (v := fun _ => exp 0) (fun _ => exp_pos _) (funext fun i => ?_)).symm
  rw [tiltedGenerator_mulVec_exp r 0 (fun _ => 0), Pi.smul_apply, zero_smul]
  simp

/-- **The scaled cumulant generating function is convex** in the increments. -/
theorem convexOn_scgf [Nonempty ι] (hr : IsRateMatrix r) (hirr : IsIrreducible r) :
    ConvexOn ℝ Set.univ (scgf r) := by
  refine ⟨convex_univ, fun h₁ _ h₂ _ a b ha hb hab => ?_⟩
  obtain ⟨u₁, hu₁⟩ := exists_eigen_exp hr hirr h₁
  obtain ⟨u₂, hu₂⟩ := exists_eigen_exp hr hirr h₂
  refine scgf_le hr hirr (a • u₁ + b • u₂) fun i => ?_
  rw [← hu₁ i, ← hu₂ i, smul_eq_mul, smul_eq_mul, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hconv := convexOn_exp.2 (Set.mem_univ (h₁ i j + u₁ j - u₁ i))
    (Set.mem_univ (h₂ i j + u₂ j - u₂ i)) ha hb hab
  simp only [smul_eq_mul] at hconv
  have harg : (a • h₁ + b • h₂) i j + (a • u₁ + b • u₂) j - (a • u₁ + b • u₂) i
      = a * (h₁ i j + u₁ j - u₁ i) + b * (h₂ i j + u₂ j - u₂ i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [harg]
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_right hconv 1) (rate_nonneg hr i j)).trans_eq ?_
  linear_combination (if i = j then 0 else r i j) * hab

/-- The scaled cumulant generating function `e(λ)` of one current is convex. -/
theorem convexOn_scgf_mul [Nonempty ι] (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    (d : ι → ι → ℝ) : ConvexOn ℝ Set.univ fun l : ℝ => scgf r (l • d) :=
  (convexOn_scgf hr hirr).comp_linearMap (LinearMap.toSpanSingleton ℝ (ι → ι → ℝ) d)

/-- In a stationary distribution the mean change of every function vanishes. -/
private theorem sum_flux_mul_sub_eq_zero {q : ι → ℝ} (hq : IsStationaryDistribution r q)
    (f : ι → ℝ) : ∑ i, ∑ j, flux r q i j * (f j - f i) = 0 := by
  have h1 : ∑ i, ∑ j, flux r q i j * (f j - f i)
      = ∑ i, (∑ j, (flux r q j i - flux r q i j)) * f i := by
    simp only [mul_sub, sub_mul, sum_sub_distrib, sum_mul]
    congr 1
    exact sum_comm
  rw [h1]
  exact sum_eq_zero fun i _ => by rw [show ∑ j, (flux r q j i - flux r q i j) = 0 from hq i,
    zero_mul]

omit [Fintype ι] in
private theorem flux_eq_mul (r : ι → ι → ℝ) (q : ι → ℝ) (i j : ι) :
    flux r q i j = q i * if i = j then 0 else r i j := by
  rw [flux, mul_ite, mul_zero]

/-- **The Perron root lies above its tangent at `0`**: `J̄ (h) ≤ e(h)`, where `J̄` is the mean
increment per unit time in the stationary state. -/
theorem meanIncrement_le_scgf [Nonempty ι] (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    {q : ι → ℝ} (hd : IsDistribution q) (hq : IsStationaryDistribution r q) (h : ι → ι → ℝ) :
    meanIncrement r q h ≤ scgf r h := by
  obtain ⟨u, hu⟩ := exists_eigen_exp hr hirr h
  have hlin : ∀ i, q i * ∑ j, (if i = j then 0 else r i j) * (h i j + u j - u i)
      ≤ q i * scgf r h := fun i => by
    refine mul_le_mul_of_nonneg_left ((sum_le_sum fun j _ => ?_).trans_eq (hu i)) (hd.nonneg i)
    refine mul_le_mul_of_nonneg_left ?_ (rate_nonneg hr i j)
    linarith [add_one_le_exp (h i j + u j - u i)]
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => hlin i
  rw [← sum_mul, hd.sum_eq_one, one_mul] at hsum
  refine le_of_eq_of_le ?_ hsum
  have hsplit : ∑ i, q i * ∑ j, (if i = j then 0 else r i j) * (h i j + u j - u i)
      = meanIncrement r q h + ∑ i, ∑ j, flux r q i j * (u j - u i) := by
    simp only [meanIncrement, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [flux_eq_mul]
    ring
  rw [hsplit, sum_flux_mul_sub_eq_zero hq, add_zero]

/-- `λ J̄ ≤ e(λ)` for one current. -/
theorem mul_meanIncrement_le_scgf [Nonempty ι] (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    {q : ι → ℝ} (hd : IsDistribution q) (hq : IsStationaryDistribution r q) (d : ι → ι → ℝ)
    (l : ℝ) : l * meanIncrement r q d ≤ scgf r (l • d) := by
  refine le_of_eq_of_le ?_ (meanIncrement_le_scgf hr hirr hd hq (l • d))
  simp only [meanIncrement, mul_sum, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- A function with `L f = 0` for the generator `L` of irreducible rates is constant. -/
private theorem eq_of_sum_rate_mul_sub_eq_zero (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    {f : ι → ℝ} (hf : ∀ i, ∑ j, (if i = j then 0 else r i j) * (f j - f i) = 0) (i j : ι) :
    f i = f j := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨m, -, hm⟩ := exists_max_image univ f univ_nonempty
  have step : ∀ a b, a ≠ b ∧ 0 < r a b → f a = f m → f b = f m := by
    intro a b hab ha
    have hnonpos : ∀ k ∈ univ, (if a = k then 0 else r a k) * (f k - f a) ≤ 0 := fun k _ =>
      mul_nonpos_of_nonneg_of_nonpos (rate_nonneg hr a k)
        (sub_nonpos.2 (ha ▸ hm k (mem_univ k)))
    have h0 := (sum_eq_zero_iff_of_nonpos hnonpos).1 (hf a) b (mem_univ b)
    rw [ite_eq_right hab.1, mul_eq_zero] at h0
    rw [← ha]
    exact sub_eq_zero.1 (h0.resolve_left hab.2.ne')
  have all : ∀ k, f k = f m := fun k => by
    induction hirr m k with
    | refl => rfl
    | tail _ hab ih => exact step _ _ hab ih
  rw [all i, all j]

/-- **The Poisson equation** `J̄ = ∑ j, r i j (d i j + f j - f i)` of a counted current has a
solution. -/
private theorem exists_poisson [Nonempty ι] (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    {q : ι → ℝ} (hd : IsDistribution q) (hq : IsStationaryDistribution r q) (d : ι → ι → ℝ) :
    ∃ f : ι → ℝ, ∀ i,
      ∑ j, (if i = j then 0 else r i j) * (d i j + f j - f i) = meanIncrement r q d := by
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun f i =>
        ∑ j, (if i = j then 0 else r i j) * (f j - f i) + ∑ k, q k * f k
      map_add' := fun f g => funext fun i => by
        have h1 : ∀ j, (if i = j then 0 else r i j) * ((f + g) j - (f + g) i)
            = (if i = j then 0 else r i j) * (f j - f i)
              + (if i = j then 0 else r i j) * (g j - g i) := fun j => by
          simp only [Pi.add_apply]; ring
        simp only [Pi.add_apply] at h1 ⊢
        simp only [h1, mul_add, sum_add_distrib]
        ring
      map_smul' := fun c f => funext fun i => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum]
        congr 1 <;> exact sum_congr rfl fun j _ => by ring }
  have hzero : ∀ f : ι → ℝ,
      ∑ i, q i * ∑ j, (if i = j then 0 else r i j) * (f j - f i) = 0 := fun f => by
    refine Eq.trans ?_ (sum_flux_mul_sub_eq_zero hq f)
    simp only [mul_sum, flux_eq_mul, mul_assoc]
  have hqL : ∀ f, ∑ i, q i * L f i = ∑ k, q k * f k := fun f => by
    have h : ∀ i, q i * L f i = q i * (∑ j, (if i = j then 0 else r i j) * (f j - f i))
        + q i * ∑ k, q k * f k := fun i => mul_add _ _ _
    rw [sum_congr rfl fun i _ => h i, sum_add_distrib, hzero, zero_add, ← sum_mul,
      hd.sum_eq_one, one_mul]
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have hmean : ∑ k, q k * f k = 0 := by
      rw [← hqL f, hf]
      simp
    have hgen : ∀ i, ∑ j, (if i = j then 0 else r i j) * (f j - f i) = 0 := fun i => by
      have := congrFun hf i
      simpa [L, hmean] using this
    funext i
    have hconst := eq_of_sum_rate_mul_sub_eq_zero hr hirr hgen
    rw [Pi.zero_apply, ← hmean]
    calc f i = ∑ k, q k * f i := by rw [← sum_mul, hd.sum_eq_one, one_mul]
      _ = ∑ k, q k * f k := sum_congr rfl fun k _ => by rw [hconst i k]
  set b : ι → ℝ := fun i => meanIncrement r q d - ∑ j, (if i = j then 0 else r i j) * d i j with hb
  obtain ⟨f, hf⟩ := LinearMap.injective_iff_surjective.1 hinj b
  have hmean : ∑ k, q k * f k = 0 := by
    have hmean_d : ∑ i, q i * ∑ j, (if i = j then 0 else r i j) * d i j = meanIncrement r q d := by
      simp only [meanIncrement, mul_sum, flux_eq_mul, mul_assoc]
    rw [← hqL f, hf]
    simp only [hb, mul_sub, sum_sub_distrib, hmean_d, ← sum_mul, hd.sum_eq_one, one_mul, sub_self]
  refine ⟨f, fun i => ?_⟩
  have h := congrFun hf i
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk, hmean, add_zero, hb] at h
  have hsplit : ∑ j, (if i = j then 0 else r i j) * (d i j + f j - f i)
      = ∑ j, (if i = j then 0 else r i j) * d i j
        + ∑ j, (if i = j then 0 else r i j) * (f j - f i) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [hsplit, h]
  ring

/-- **The derivative of the scaled cumulant generating function at `0` is the stationary
current.** -/
theorem hasDerivAt_scgf [Nonempty ι] (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    {q : ι → ℝ} (hd : IsDistribution q) (hq : IsStationaryDistribution r q) (d : ι → ι → ℝ) :
    HasDerivAt (fun l : ℝ => scgf r (l • d)) (meanIncrement r q d) 0 := by
  obtain ⟨f, hf⟩ := exists_poisson hr hirr hd hq d
  set J := meanIncrement r q d with hJ
  set g : ι → ℝ → ℝ := fun i l =>
    ∑ j, (if i = j then 0 else r i j) * (exp (l * (d i j + f j - f i)) - 1) with hg
  have hg' : ∀ i, HasDerivAt (g i) J 0 := fun i => by
    have h := HasDerivAt.fun_sum (u := univ) fun j (_ : j ∈ univ) =>
      ((((hasDerivAt_id (0 : ℝ)).mul_const (d i j + f j - f i)).exp.sub_const 1).const_mul
        (if i = j then 0 else r i j))
    simp only [id, zero_mul, exp_zero, one_mul] at h
    rwa [hf i] at h
  have hg0 : ∀ i, g i 0 = 0 := fun i => by simp [hg]
  have hupper : ∀ l, scgf r (l • d) - l * J ≤ ∑ i, |g i l - l * J| := fun l => by
    have h : scgf r (l • d) ≤ l * J + ∑ i, |g i l - l * J| := by
      refine scgf_le hr hirr (fun i => l * f i) fun i => ?_
      have harg : ∀ j, (l • d) i j + l * f j - l * f i = l * (d i j + f j - f i) := fun j => by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      simp only [harg]
      have h1 : g i l - l * J ≤ ∑ k, |g k l - l * J| :=
        (le_abs_self _).trans (single_le_sum (f := fun k => |g k l - l * J|)
          (fun _ _ => abs_nonneg _) (mem_univ i))
      exact sub_le_iff_le_add'.1 h1
    linarith
  have h0 : scgf r ((0 : ℝ) • d) = 0 := by rw [zero_smul, scgf_zero hr hirr]
  rw [hasDerivAt_iff_isLittleO]
  have hlittle : (fun l : ℝ => ∑ i, |g i l - l * J|) =o[nhds 0] fun l => l - 0 := by
    refine IsLittleO.fun_sum fun i _ => ?_
    have h := hasDerivAt_iff_isLittleO.1 (hg' i)
    simp only [hg0, sub_zero, smul_eq_mul] at h ⊢
    exact h.norm_left
  refine IsBigO.trans_isLittleO (IsBigO.of_norm_le fun l => ?_) hlittle
  rw [h0, sub_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg]
  · exact hupper l
  · exact sub_nonneg.2 (mul_meanIncrement_le_scgf hr hirr hd hq d l)

end PhysicsMath.StatisticalMechanics.CurrentFluctuations
