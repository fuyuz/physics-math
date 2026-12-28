module

public import PhysicsMath.Mathematics.LegendreTransform
public import PhysicsMath.StatisticalMechanics.CurrentFluctuations.TiltedGenerator

/-!
# The symmetry of Gallavotti and Cohen

For reversible rates let `σ i j = log (r i j / r j i)` be the entropy given to the environment in the
jump `i → j`. The tilted generators at `λ σ` and `(-1-λ) σ` are transposes of each other, so the
scaled cumulant generating function obeys `e(λ) = e(-1-λ)`, and the rate function
`I(s) = sup_λ (λ s - e(λ))` obeys `I(-s) = I(s) + s`. The same holds for one or several currents
`d_k` whose combination with the affinities `A_k` differs from `σ` by a difference of a potential:
`σ i j = ∑ k, A k d k i j + φ j - φ i`.

## Physical assumptions
Those of `StochasticThermodynamics.Postulates`: a Markov jump process with rates that do not depend
on time, and reversible jumps (`IsReversible`).

## Main definitions
- `entropyIncrement r`, `rateFunction r d`, `jointRateFunction r d`

## Main results
- `scgf_eq_of_reverse`: the general form
- `scgf_gallavottiCohen`: `e(λ) = e(-1-λ)` for the entropy production
- `scgf_current_symmetry`, `scgf_currents_symmetry`: `e(λ) = e(-A-λ)`
- `rateFunction_neg_entropy`: **`I(-s) = I(s) + s`**
- `rateFunction_neg_current`, `jointRateFunction_neg`

## Not covered
The symmetry of the response coefficients near equilibrium is not derived from it here; Onsager's
relations are proved in `StochasticThermodynamics.NearEquilibrium`.

## References
- G. Gallavotti, E. G. D. Cohen, *Dynamical ensembles in nonequilibrium statistical mechanics*,
  Phys. Rev. Lett. **74**, 2694 (1995)
- J. L. Lebowitz, H. Spohn, *A Gallavotti–Cohen-type symmetry in the large deviation functional for
  stochastic dynamics*, J. Stat. Phys. **95**, 333 (1999)
-/

@[expose] public section

open Real Finset Matrix
open PhysicsMath.Mathematics PhysicsMath.Mathematics.PerronFrobenius
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics

namespace PhysicsMath.StatisticalMechanics.CurrentFluctuations

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r h h' d : ι → ι → ℝ}

/-- The entropy `log (r i j / r j i)` given to the environment in the jump `i → j`. -/
noncomputable def entropyIncrement (r : ι → ι → ℝ) (i j : ι) : ℝ := log (r i j / r j i)

omit [Fintype ι] [DecidableEq ι] in
theorem entropyIncrement_swap (r : ι → ι → ℝ) (i j : ι) :
    entropyIncrement r j i = -entropyIncrement r i j := by
  rw [entropyIncrement, entropyIncrement, ← log_inv, inv_div]

/-- **The symmetry of the scaled cumulant generating function**: if the increments `h'` are those of
the reversed jumps, corrected by the entropy production and a potential, then `e(h') = e(h)`. -/
theorem scgf_eq_of_reverse [Nonempty ι] (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    (hrev : IsReversible r) (φ : ι → ℝ)
    (hh : ∀ i j, i ≠ j → 0 < r i j → h' i j = h j i + φ j - φ i - entropyIncrement r i j) :
    scgf r h' = scgf r h := by
  have hT := isIrreducibleMetzler_tiltedGenerator hr hirr h
  obtain ⟨v, hv, hev⟩ := exists_pos_eigenvector hT.transpose
  rw [perronRoot_transpose hT] at hev
  have hentry : ∀ i j, tiltedGenerator r h' i j * exp (-φ j)
      = exp (-φ i) * (tiltedGenerator r h)ᵀ i j := by
    intro i j
    rw [transpose_apply]
    rcases eq_or_ne i j with rfl | hij
    · rw [tiltedGenerator_self, tiltedGenerator_self, mul_comm]
    rw [tiltedGenerator_of_ne hij, tiltedGenerator_of_ne hij.symm]
    rcases (hr i j hij).eq_or_lt with h0 | hpos
    · have h0' : r j i = 0 :=
        ((hr j i hij.symm).eq_or_lt.resolve_right fun hji =>
          ((hrev i j hij).2 hji).ne h0).symm
      rw [← h0, h0', zero_mul, zero_mul, zero_mul, mul_zero]
    have hpos' : 0 < r j i := (hrev i j hij).1 hpos
    have hratio : r i j * exp (-entropyIncrement r i j) = r j i := by
      rw [← entropyIncrement_swap, entropyIncrement, exp_log (div_pos hpos' hpos),
        mul_div_cancel₀ _ hpos.ne']
    have hexp : exp (h' i j) * exp (-φ j)
        = exp (-φ i) * exp (h j i) * exp (-entropyIncrement r i j) := by
      rw [← exp_add, ← exp_add, ← exp_add, hh i j hij hpos]
      congr 1
      ring
    rw [mul_assoc, hexp, ← hratio]
    ring
  have hev' : tiltedGenerator r h' *ᵥ (fun j => exp (-φ j) * v j)
      = scgf r h • fun j => exp (-φ j) * v j := by
    funext i
    have h1 : (tiltedGenerator r h' *ᵥ fun j => exp (-φ j) * v j) i
        = exp (-φ i) * ((tiltedGenerator r h)ᵀ *ᵥ v) i := by
      simp only [mulVec, dotProduct, mul_sum, ← mul_assoc, hentry]
    rw [h1, hev]
    simp only [Pi.smul_apply, smul_eq_mul, scgf]
    ring
  exact (eq_perronRoot (isIrreducibleMetzler_tiltedGenerator hr hirr h')
    (fun j => mul_pos (exp_pos _) (hv j)) hev').symm

/-- **The symmetry of Gallavotti and Cohen** for the entropy production:
`e(-1-λ) = e(λ)`. -/
theorem scgf_gallavottiCohen [Nonempty ι] (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    (hrev : IsReversible r) (l : ℝ) :
    scgf r ((-1 - l) • entropyIncrement r) = scgf r (l • entropyIncrement r) := by
  refine scgf_eq_of_reverse hr hirr hrev 0 fun i j _ _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, entropyIncrement_swap r i j]
  ring

/-- **The symmetry for several currents** with the affinities `A`: if
`σ i j = ∑ k, A k d k i j + φ j - φ i`, then `e(-A-λ) = e(λ)`. -/
theorem scgf_currents_symmetry [Nonempty ι] {κ : Type*} [Fintype κ] (hr : IsRateMatrix r)
    (hirr : IsIrreducible r) (hrev : IsReversible r) {d : κ → ι → ι → ℝ}
    (hd : ∀ k i j, d k j i = -d k i j) (A : κ → ℝ) (φ : ι → ℝ)
    (hA : ∀ i j, i ≠ j → 0 < r i j → entropyIncrement r i j = ∑ k, A k * d k i j + φ j - φ i)
    (l : κ → ℝ) : scgf r (∑ k, (-A - l) k • d k) = scgf r (∑ k, l k • d k) := by
  refine scgf_eq_of_reverse hr hirr hrev φ fun i j hij hpos => ?_
  have h1 : ∑ k, (-A k - l k) * d k i j = -∑ k, A k * d k i j - ∑ k, l k * d k i j := by
    rw [← sum_neg_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  have h2 : ∑ k, l k * d k j i = -∑ k, l k * d k i j := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun k _ => by rw [hd, mul_neg]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.neg_apply]
  rw [h1, h2, hA i j hij hpos]
  ring

/-- **The symmetry for one current** with the affinity `A`: if `σ i j = A d i j + φ j - φ i`, then
`e(-A-λ) = e(λ)`. -/
theorem scgf_current_symmetry [Nonempty ι] (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    (hrev : IsReversible r) (hd : ∀ i j, d j i = -d i j) (A : ℝ) (φ : ι → ℝ)
    (hA : ∀ i j, i ≠ j → 0 < r i j → entropyIncrement r i j = A * d i j + φ j - φ i) (l : ℝ) :
    scgf r ((-A - l) • d) = scgf r (l • d) := by
  refine scgf_eq_of_reverse hr hirr hrev φ fun i j hij hpos => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hd i j, hA i j hij hpos]
  ring

/-- The **rate function** of the current with the increments `d`: the Legendre transform
`I(s) = sup_λ (λ s - e(λ))`. -/
noncomputable def rateFunction (r d : ι → ι → ℝ) : ℝ → EReal :=
  legendre fun l => scgf r (l • d)

/-- The rate function of several currents, `I(s) = sup_λ (λ ⬝ s - e(λ))`. -/
noncomputable def jointRateFunction {κ : Type*} [Fintype κ] (r : ι → ι → ℝ) (d : κ → ι → ι → ℝ) :
    (κ → ℝ) → EReal :=
  legendreMulti fun l => scgf r (∑ k, l k • d k)

/-- The rate function is nonnegative. -/
theorem rateFunction_nonneg [Nonempty ι] (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    (d : ι → ι → ℝ) (s : ℝ) : 0 ≤ rateFunction r d s :=
  legendre_nonneg (by rw [zero_smul, scgf_zero hr hirr]) s

/-- **The fluctuation theorem for the rate function of a current**: `I(-s) = I(s) + A s`. -/
theorem rateFunction_neg_current [Nonempty ι] (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    (hrev : IsReversible r) (hd : ∀ i j, d j i = -d i j) (A : ℝ) (φ : ι → ℝ)
    (hA : ∀ i j, i ≠ j → 0 < r i j → entropyIncrement r i j = A * d i j + φ j - φ i) (s : ℝ) :
    rateFunction r d (-s) = rateFunction r d s + ((A * s : ℝ) : EReal) :=
  legendre_neg_of_symmetric (fun l => scgf_current_symmetry hr hirr hrev hd A φ hA l) s

/-- The same for several currents: `I(-s) = I(s) + A ⬝ s`. -/
theorem jointRateFunction_neg [Nonempty ι] {κ : Type*} [Fintype κ] (hr : IsRateMatrix r)
    (hirr : IsIrreducible r) (hrev : IsReversible r) {d : κ → ι → ι → ℝ}
    (hd : ∀ k i j, d k j i = -d k i j) (A : κ → ℝ) (φ : ι → ℝ)
    (hA : ∀ i j, i ≠ j → 0 < r i j → entropyIncrement r i j = ∑ k, A k * d k i j + φ j - φ i)
    (s : κ → ℝ) :
    jointRateFunction r d (-s) = jointRateFunction r d s + ((A ⬝ᵥ s : ℝ) : EReal) :=
  legendreMulti_neg_of_symmetric
    (fun l => scgf_currents_symmetry hr hirr hrev hd A φ hA l) s

/-- **The fluctuation theorem of Gallavotti and Cohen** for the rate function of the entropy
production: `I(-s) = I(s) + s`. -/
theorem rateFunction_neg_entropy [Nonempty ι] (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    (hrev : IsReversible r) (s : ℝ) :
    rateFunction r (entropyIncrement r) (-s)
      = rateFunction r (entropyIncrement r) s + (s : EReal) := by
  have h := legendre_neg_of_symmetric (A := 1)
    (e := fun l => scgf r (l • entropyIncrement r))
    (fun l => scgf_gallavottiCohen hr hirr hrev l) s
  rwa [one_mul] at h

end PhysicsMath.StatisticalMechanics.CurrentFluctuations
