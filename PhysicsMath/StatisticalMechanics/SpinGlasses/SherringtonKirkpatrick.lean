module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Subadditive
public import PhysicsMath.Mathematics.GaussianLogSumProducts
public import PhysicsMath.Mathematics.GriffithsInequalities
public import PhysicsMath.StatisticalMechanics.Canonical.Distribution

/-!
# The model of Sherrington and Kirkpatrick and its thermodynamic limit

`N` spins `σ i = ±1`, each pair coupled by a random coupling that does not change while the spins
move (*quenched* disorder):

`H(σ) = -(1/√(2N)) ∑_{i,j} g i j σ i σ j - (h/β) ∑ σ i`,

with independent standard Gaussian `g i j`, so that the Boltzmann factor is
`exp((β/√(2N)) ∑ g i j σ i σ j + h ∑ σ i)`. The energies of two states have the covariance
`N R² / 2`, with the *overlap* `R = (1/N) ∑ σ i τ i`. The canonical distribution is that of
`Canonical/`, and the average over the disorder is taken of the free energy:
`p_N(β, h) = E[log Z_N] / N`.

Guerra and Toninelli: `E log Z` is superadditive in the number of spins, by Gaussian interpolation
between one system of `N + M` spins and two systems of `N` and `M` spins. So the thermodynamic
limit exists and equals the supremum.

## Physical assumptions
No new postulate. The energy and the distribution of the couplings are inputs that describe the
system.

## Not covered
Convergence for typical disorder (only the mean), the value of the limit (Parisi's formula), see
`SherringtonKirkpatrickGuerra.lean` and `SherringtonKirkpatrickHighTemperature.lean`.

## Main definitions
- `skEnergy`: the energy for one realization of the couplings
- `skPressure`: `p_N(β, h)`
- `skLimit`: its limit

## Main results
- `integrable_log_partitionFunction_sk`: `log Z` is integrable
- `skPressure_le`: `p_N ≤ log 2 + log cosh h + β² / 4`
- `gaussianLogSum_sk_add_le`: superadditivity of `E log Z`
- `tendsto_skPressure`: **the thermodynamic limit exists** and `p_N ≤ skLimit`
- `gaussianLogSum_sk_eq_pairs`: the same `E log Z` with one coupling for each pair `i < j`

## References
- D. Sherrington, S. Kirkpatrick, *Solvable model of a spin-glass*, Phys. Rev. Lett. **35**, 1792
  (1975)
- F. Guerra, F. L. Toninelli, *The thermodynamic limit in mean field spin glass models*, Commun.
  Math. Phys. **230**, 71 (2002)
-/

@[expose] public section

open MeasureTheory Real Finset Filter PhysicsMath.Mathematics
  PhysicsMath.StatisticalMechanics.Canonical
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.SpinGlasses

variable {V : Type*} [Fintype V] [DecidableEq V] {β h : ℝ}

/-- The overlap `∑ σ i τ i` of two states, `N` times the overlap `R`. -/
def overlapSum (σ τ : V → ℤˣ) : ℝ := ∑ i, signValue (σ i) * signValue (τ i)

/-- The energy `-(1/√(2N)) ∑ g i j σ i σ j - (h/β) ∑ σ i`. -/
noncomputable def skEnergy (β h : ℝ) (g : V × V → ℝ) (σ : V → ℤˣ) : ℝ :=
  -(1 / √(2 * Fintype.card V)) * ∑ p : V × V, g p * (signValue (σ p.1) * signValue (σ p.2))
    - h / β * ∑ i, signValue (σ i)

/-- The part `exp(h ∑ σ i)` of the Boltzmann factor. -/
noncomputable def skWeight (h : ℝ) (σ : V → ℤˣ) : ℝ := exp (h * ∑ i, signValue (σ i))

/-- The coefficients of the couplings in the exponent of the Boltzmann factor. -/
noncomputable def skCoeff (β : ℝ) (σ : V → ℤˣ) (p : V × V) : ℝ :=
  β / √(2 * Fintype.card V) * (signValue (σ p.1) * signValue (σ p.2))

/-- `p_N(β, h) = E[log Z_N] / N`. -/
noncomputable def skPressure (N : ℕ) (β h : ℝ) : ℝ :=
  gaussianLogSum (skWeight (V := Fin N) h) (skCoeff β) / N

/-- The limit of `p_N(β, h)`; by `tendsto_skPressure` it is the supremum. -/
noncomputable def skLimit (β h : ℝ) : ℝ := ⨆ N, skPressure N β h

omit [DecidableEq V] in
theorem skWeight_pos (h : ℝ) (σ : V → ℤˣ) : 0 < skWeight h σ := exp_pos _

theorem expSum_sk (hβ : β ≠ 0) (g : V × V → ℝ) :
    expSum (skWeight h) (skCoeff β) g = partitionFunction (skEnergy β h g) β := by
  refine sum_congr rfl fun σ _ => ?_
  have e : -β * skEnergy β h g σ
      = h * ∑ i, signValue (σ i) + ∑ p, skCoeff β σ p * g p := by
    have : ∑ p, skCoeff β σ p * g p = β / √(2 * Fintype.card V)
        * ∑ p : V × V, g p * (signValue (σ p.1) * signValue (σ p.2)) := by
      rw [mul_sum]
      exact sum_congr rfl fun p _ => by
        rw [skCoeff]
        ring
    rw [this, skEnergy]
    field_simp
    ring
  rw [e, exp_add, skWeight]

/-- `log Z` is integrable, and `skPressure` is the mean of `log Z` per spin. -/
theorem integrable_log_partitionFunction_sk (hβ : β ≠ 0) :
    Integrable (fun g => log (partitionFunction (skEnergy (V := V) β h g) β))
      (stdGaussianPi (V × V)) := by
  simpa only [expSum_sk hβ] using
    integrable_log_expSum (w := skWeight (V := V) h) (c := skCoeff β) (skWeight_pos h)

theorem skPressure_eq (N : ℕ) (hβ : β ≠ 0) :
    skPressure N β h = (∫ g, log (partitionFunction (skEnergy (V := Fin N) β h g) β)
      ∂stdGaussianPi (Fin N × Fin N)) / N := by
  simp only [skPressure, gaussianLogSum, expSum_sk hβ]

omit [DecidableEq V] in
/-- The energies of two states have the covariance `N R² / 2`, times `β²`. -/
theorem gaussianCov_skCoeff (β : ℝ) (σ τ : V → ℤˣ) :
    gaussianCov (skCoeff β) σ τ = β ^ 2 / (2 * Fintype.card V) * overlapSum σ τ ^ 2 := by
  have hs : √(2 * Fintype.card V) ^ 2 = 2 * (Fintype.card V : ℝ) := sq_sqrt (by positivity)
  have e : β ^ 2 / (2 * Fintype.card V) = (β / √(2 * Fintype.card V)) ^ 2 := by
    rw [div_pow, hs]
  rw [e, sq (overlapSum σ τ), overlapSum, sum_mul_sum, ← Fintype.sum_prod_type', mul_sum,
    gaussianCov]
  exact sum_congr rfl fun p _ => by
    simp only [skCoeff]
    ring

omit [DecidableEq V] in
theorem overlapSum_self (σ : V → ℤˣ) : overlapSum σ σ = Fintype.card V := by
  have : ∀ i, signValue (σ i) * signValue (σ i) = 1 := fun i => by
    rw [← map_mul, Int.units_mul_self, map_one]
  simp [overlapSum, this]

omit [DecidableEq V] in
theorem gaussianCov_skCoeff_self (β : ℝ) (σ : V → ℤˣ) :
    gaussianCov (skCoeff β) σ σ = β ^ 2 * Fintype.card V / 2 := by
  rw [gaussianCov_skCoeff, overlapSum_self]
  rcases eq_or_ne (Fintype.card V : ℝ) 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- A sum over the states of `∏ f(σ i)` factorizes over the sites. -/
theorem sum_exp_sum_signValue (x : V → ℝ) :
    ∑ σ : V → ℤˣ, exp (∑ i, x i * signValue (σ i)) = ∏ i, 2 * cosh (x i) := by
  have h : ∀ i, 2 * cosh (x i) = ∑ u : ℤˣ, exp (x i * signValue u) := fun i => by
    have : (univ : Finset ℤˣ) = {1, -1} := by decide
    rw [this, sum_pair (by decide), signValue_one, signValue_neg_one, mul_one, mul_neg_one,
      cosh_eq]
    ring
  simp only [h, Fintype.prod_sum, exp_sum]

/-- The annealed bound `p_N(β, h) ≤ log 2 + log cosh h + β² / 4`. -/
theorem skPressure_le (N : ℕ) (β h : ℝ) :
    skPressure N β h ≤ log 2 + log (cosh h) + β ^ 2 / 4 := by
  rcases N.eq_zero_or_pos with rfl | hN
  · have := log_nonneg (one_le_cosh h)
    have := log_nonneg (x := 2) one_le_two
    simp only [skPressure, CharP.cast_eq_zero, div_zero]
    positivity
  have hle := gaussianLogSum_le_log (w := skWeight (V := Fin N) h) (c := skCoeff β)
    (skWeight_pos h)
  have hsum : ∑ σ : Fin N → ℤˣ, skWeight h σ * exp (gaussianCov (skCoeff β) σ σ / 2)
      = (2 * cosh h) ^ N * exp (β ^ 2 * N / 4) := by
    simp only [gaussianCov_skCoeff_self, Fintype.card_fin, ← sum_mul]
    congr 1
    · have h1 := sum_exp_sum_signValue (V := Fin N) fun _ => h
      simp only [prod_const, card_univ, Fintype.card_fin] at h1
      rw [← h1]
      exact sum_congr rfl fun σ _ => by rw [skWeight, mul_sum]
    · ring_nf
  rw [hsum, log_mul (pow_ne_zero _ (mul_pos two_pos (cosh_pos h)).ne') (exp_ne_zero _), log_exp,
    log_pow, log_mul two_ne_zero (cosh_pos h).ne'] at hle
  rw [skPressure, div_le_iff₀ (Nat.cast_pos.2 hN)]
  exact hle.trans_eq (by ring)

/-- `E log Z` depends only on the number of spins. -/
theorem gaussianLogSum_sk_congr {W : Type*} [Fintype W] [DecidableEq W] (e : V ≃ W)
    (β h : ℝ) :
    gaussianLogSum (skWeight (V := V) h) (skCoeff β)
      = gaussianLogSum (skWeight (V := W) h) (skCoeff β) := by
  set f : (V → ℤˣ) ≃ (W → ℤˣ) := e.arrowCongr (Equiv.refl _)
  have hw : ∀ σ : V → ℤˣ, skWeight h (f σ) = skWeight h σ := fun σ => by
    refine congrArg (fun x => exp (h * x)) ?_
    exact Equiv.sum_comp e.symm fun i => signValue (σ i)
  have hov : ∀ σ τ : V → ℤˣ, overlapSum (f σ) (f τ) = overlapSum σ τ := fun σ τ =>
    Equiv.sum_comp e.symm fun i => signValue (σ i) * signValue (τ i)
  rw [← gaussianLogSum_comp_equiv f]
  simp only [hw]
  refine gaussianLogSum_congr (skWeight_pos h) fun σ τ => ?_
  have : gaussianCov (fun σ => skCoeff β (f σ)) σ τ = gaussianCov (skCoeff β) (f σ) (f τ) := rfl
  rw [this, gaussianCov_skCoeff, gaussianCov_skCoeff, hov, Fintype.card_congr e]

/-- `(a + b)² / (n + m) ≤ a² / n + b² / m`, also if one of `n`, `m` vanishes together with the
corresponding term. -/
private theorem sq_add_div_le {a b n m : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (ha : n = 0 → a = 0)
    (hb : m = 0 → b = 0) : (a + b) ^ 2 / (n + m) ≤ a ^ 2 / n + b ^ 2 / m := by
  rcases hn.eq_or_lt with h | h
  · simp [ha h.symm, ← h]
  rcases hm.eq_or_lt with h' | h'
  · simp [hb h'.symm, ← h']
  have e : a ^ 2 / n + b ^ 2 / m - (a + b) ^ 2 / (n + m)
      = (a * m - b * n) ^ 2 / (n * m * (n + m)) := by
    field_simp
    ring
  have : 0 ≤ (a * m - b * n) ^ 2 / (n * m * (n + m)) := by positivity
  linarith

/-- **Superadditivity** (Guerra, Toninelli): `E log Z_N + E log Z_M ≤ E log Z_{N+M}`. -/
theorem gaussianLogSum_sk_add_le (N M : ℕ) (β h : ℝ) :
    gaussianLogSum (skWeight (V := Fin N) h) (skCoeff β)
        + gaussianLogSum (skWeight (V := Fin M) h) (skCoeff β)
      ≤ gaussianLogSum (skWeight (V := Fin (N + M)) h) (skCoeff β) := by
  set f : (Fin (N + M) → ℤˣ) ≃ (Fin N → ℤˣ) × (Fin M → ℤˣ) :=
    (Fin.appendEquiv N M).symm
  set Y : (Fin (N + M) → ℤˣ) → (Fin N × Fin N) ⊕ (Fin M × Fin M) → ℝ := fun σ =>
    Sum.elim (skCoeff β (f σ).1) (skCoeff β (f σ).2) with hY
  have hsplit : ∀ (σ τ : Fin (N + M) → ℤˣ),
      overlapSum σ τ = overlapSum (f σ).1 (f τ).1 + overlapSum (f σ).2 (f τ).2 :=
    fun σ τ => Fin.sum_univ_add fun i => signValue (σ i) * signValue (τ i)
  have hw : ∀ σ : Fin (N + M) → ℤˣ,
      skWeight h σ = skWeight h (f σ).1 * skWeight h (f σ).2 := fun σ => by
    rw [skWeight, skWeight, skWeight, ← exp_add, ← mul_add]
    exact congrArg (fun x => exp (h * x)) (Fin.sum_univ_add fun i => signValue (σ i))
  have hprod : gaussianLogSum (skWeight (V := Fin (N + M)) h) Y
      = gaussianLogSum (skWeight (V := Fin N) h) (skCoeff β)
        + gaussianLogSum (skWeight (V := Fin M) h) (skCoeff β) := by
    rw [← gaussianLogSum_prod (skWeight_pos h) (skWeight_pos h),
      ← gaussianLogSum_comp_equiv f]
    simp only [← hw, hY]
  have hcov : ∀ σ τ, gaussianCov Y σ τ
      = gaussianCov (skCoeff β) (f σ).1 (f τ).1
        + gaussianCov (skCoeff β) (f σ).2 (f τ).2 := fun σ τ => by
    simp only [gaussianCov, hY, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have h0 : ∀ K : ℕ, (K : ℝ) = 0 → ∀ σ τ : Fin K → ℤˣ, overlapSum σ τ = 0 := by
    intro K hK σ τ
    obtain rfl : K = 0 := Nat.cast_eq_zero.1 hK
    simp [overlapSum]
  have key := le_gaussianLogSum_sub (w := skWeight (V := Fin (N + M)) h) (skWeight_pos h)
    (a := skCoeff β) (b := Y) (d := 0) (e := 0) (fun σ => by
      rw [hcov, gaussianCov_skCoeff_self, gaussianCov_skCoeff_self, gaussianCov_skCoeff_self]
      simp only [Fintype.card_fin, Nat.cast_add]
      ring) (fun σ τ => by
      -- the convexity of the square
      have h := mul_le_mul_of_nonneg_left
        (sq_add_div_le (a := overlapSum (f σ).1 (f τ).1) (b := overlapSum (f σ).2 (f τ).2)
          (Nat.cast_nonneg (α := ℝ) N) (Nat.cast_nonneg (α := ℝ) M)
          (fun hN => h0 N hN _ _) (fun hM => h0 M hM _ _))
        (div_nonneg (sq_nonneg β) zero_le_two)
      rw [sub_nonpos, hcov, gaussianCov_skCoeff, gaussianCov_skCoeff, gaussianCov_skCoeff, hsplit]
      simp only [Fintype.card_fin, Nat.cast_add, div_mul_eq_div_div]
      refine le_trans (le_of_eq (by ring)) (h.trans_eq (by ring)))
  rw [hprod] at key
  linarith

/-- **The thermodynamic limit of the model of Sherrington and Kirkpatrick exists** (Guerra,
Toninelli), and every `p_N` is at most the limit. -/
theorem tendsto_skPressure (β h : ℝ) :
    Tendsto (fun N => skPressure N β h) atTop (𝓝 (skLimit β h))
      ∧ ∀ N, skPressure N β h ≤ skLimit β h := by
  set u : ℕ → ℝ := fun N => -gaussianLogSum (skWeight (V := Fin N) h) (skCoeff β) with hu
  have hsub : Subadditive u := fun N M => by
    have := gaussianLogSum_sk_add_le N M β h
    simp only [hu]
    linarith
  have hup : ∀ N, u N / N = -skPressure N β h := fun N => by
    rw [hu, skPressure, neg_div]
  have hbdd : BddBelow (Set.range fun N => u N / N) := by
    refine ⟨-(log 2 + log (cosh h) + β ^ 2 / 4), ?_⟩
    rintro _ ⟨N, rfl⟩
    simp only [hup]
    exact neg_le_neg (skPressure_le N β h)
  have hlim : Tendsto (fun N => skPressure N β h) atTop (𝓝 (-hsub.lim)) := by
    have := (hsub.tendsto_lim hbdd).neg
    simpa only [hup, neg_neg] using this
  have hge : ∀ N, N ≠ 0 → skPressure N β h ≤ -hsub.lim := fun N hN => by
    have := hsub.lim_le_div hbdd hN
    rw [hup] at this
    linarith
  -- the pressure is nonnegative, so the value `0` at `N = 0` does not exceed the limit
  have hpos : 0 ≤ skPressure 1 β h := by
    have h1 := log_le_gaussianLogSum (w := skWeight (V := Fin 1) h) (skWeight_pos h)
      (skCoeff β) 1
    have h2 := log_le_gaussianLogSum (w := skWeight (V := Fin 1) h) (skWeight_pos h)
      (skCoeff β) (-1)
    simp only [skWeight, log_exp, Pi.one_apply, Pi.neg_apply, signValue_one, signValue_neg,
      univ_unique, sum_singleton, mul_one, mul_neg] at h1 h2
    rw [skPressure, Nat.cast_one, div_one]
    linarith
  have hall : ∀ N, skPressure N β h ≤ -hsub.lim := fun N => by
    rcases eq_or_ne N 0 with rfl | hN
    · have : skPressure 0 β h = 0 := by simp [skPressure]
      rw [this]
      exact hpos.trans (hge 1 one_ne_zero)
    · exact hge N hN
  have hbdd' : BddAbove (Set.range fun N => skPressure N β h) :=
    ⟨-hsub.lim, Set.forall_mem_range.2 hall⟩
  have he : skLimit β h = -hsub.lim :=
    le_antisymm (ciSup_le hall) (le_of_tendsto' hlim fun N => le_ciSup hbdd' N)
  exact ⟨he ▸ hlim, fun N => le_ciSup hbdd' N⟩

/-! ### One coupling for each pair -/

/-- The coefficients for the energy `-(1/√N) ∑_{i<j} J i j σ i σ j` with one independent coupling
for each pair. -/
noncomputable def skPairCoeff (β : ℝ) {N : ℕ} (σ : Fin N → ℤˣ)
    (p : {p : Fin N × Fin N // p.1 < p.2}) : ℝ :=
  β / √N * (signValue (σ p.1.1) * signValue (σ p.1.2))

private theorem two_mul_sum_lt {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, x i * x i = 1) :
    2 * ∑ p : {p : Fin N × Fin N // p.1 < p.2}, x p.1.1 * x p.1.2
      = (∑ i, x i) ^ 2 - N := by
  have hsum : ∑ p : {p : Fin N × Fin N // p.1 < p.2}, x p.1.1 * x p.1.2
      = ∑ i, ∑ j, if i < j then x i * x j else 0 := by
    rw [← Fintype.sum_prod_type' (f := fun i j => if i < j then x i * x j else 0),
      ← sum_filter]
    exact (sum_subtype _ (by simp) fun p : Fin N × Fin N => x p.1 * x p.2).symm
  have hsplit : ∀ i j : Fin N, x i * x j
      = (if i < j then x i * x j else 0) + (if j < i then x j * x i else 0)
        + if i = j then 1 else 0 := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp [hx]
    · simp [h, h.ne', h.not_gt, mul_comm]
  have h2 : (∑ i, x i) ^ 2 = (∑ i, ∑ j, if i < j then x i * x j else 0)
      + (∑ i, ∑ j, if j < i then x j * x i else 0) + N := by
    rw [sq, sum_mul_sum]
    conv_lhs => enter [2, i, 2, j]; rw [hsplit i j]
    simp [sum_add_distrib]
  rw [sum_comm (f := fun i j : Fin N => if j < i then x j * x i else 0)] at h2
  rw [hsum, h2]
  ring

/-- **One coupling for each pair** gives the same `E log Z`: the diagonal terms `i = j` are a
constant of mean zero, and `(g i j + g j i) / √2` is again a standard Gaussian variable. -/
theorem gaussianLogSum_sk_eq_pairs (N : ℕ) (β h : ℝ) :
    gaussianLogSum (skWeight (V := Fin N) h) (skCoeff β)
      = gaussianLogSum (skWeight (V := Fin N) h) (skPairCoeff β) := by
  set r : ℝ := if N = 0 then 0 else β / √2 with hr
  rw [← gaussianLogSum_sumElim_const (skWeight_pos h) (skPairCoeff β) r]
  refine gaussianLogSum_congr (skWeight_pos h) fun σ τ => ?_
  have hpair : gaussianCov (fun σ => Sum.elim (skPairCoeff β σ) (fun _ : Unit => r)) σ τ
      = (β / √N) ^ 2 * (∑ p : {p : Fin N × Fin N // p.1 < p.2},
          (signValue (σ p.1.1) * signValue (τ p.1.1))
            * (signValue (σ p.1.2) * signValue (τ p.1.2))) + r ^ 2 := by
    simp only [gaussianCov, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, univ_unique,
      sum_singleton, skPairCoeff]
    rw [mul_sum, sq r]
    exact congrArg (· + r * r) (sum_congr rfl fun p _ => by ring)
  rw [hpair, gaussianCov_skCoeff, Fintype.card_fin, overlapSum]
  rcases eq_or_ne N 0 with rfl | hN
  · simp [hr]
  have h1 : ∀ i, signValue (σ i) * signValue (τ i) * (signValue (σ i) * signValue (τ i)) = 1 := by
    intro i
    rw [← map_mul, ← map_mul, Int.units_mul_self, map_one]
  have h2 := two_mul_sum_lt (fun i => signValue (σ i) * signValue (τ i)) h1
  generalize (∑ p : {p : Fin N × Fin N // p.1 < p.2},
    signValue (σ p.1.1) * signValue (τ p.1.1) * (signValue (σ p.1.2) * signValue (τ p.1.2)))
      = P at h2 ⊢
  generalize (∑ i, signValue (σ i) * signValue (τ i)) = S at h2 ⊢
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [hr, ite_eq_right hN, div_pow, div_pow, sq_sqrt (Nat.cast_nonneg _), sq_sqrt zero_le_two]
  field_simp
  linear_combination (-β ^ 2) * h2

end PhysicsMath.StatisticalMechanics.SpinGlasses
