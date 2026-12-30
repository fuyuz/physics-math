module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Order.Interval.Finset.Fin
public import PhysicsMath.Mathematics.FinConsIntegral

/-!
# Configurations of particles with a pair interaction

`N` classical particles with positions `x i` in a space `X`, with a pair potential `u` at inverse
temperature `β`. Hard cores have to be allowed, so everything is written with the **Boltzmann
factor** `e(t) = exp (-β u(t)) ∈ [0, ∞)` of the difference `t` of two positions; `u = +∞` means
`e = 0`. The positions are integrated with a finite measure `μ`; for particles in a region `Λ` it
is the volume restricted to `Λ`. Everything in this file is exact.

## Physical assumptions
- The interaction is a sum over pairs of a function of the difference of the positions (an input
  that describes the system), and it is **stable**: `∏_{i<j} e(x i - x j) ≤ exp (b N)`, that is,
  the potential energy is at least `-b N/β`.

## Main definitions
- `boltzmannWeight`: `∏_{i<j} e(x i - x j)`
- `IsStableFactor`: a measurable, even, nonnegative and stable Boltzmann factor
- `insertion`: `∫ ∏_{k,i} e(y k - x i) ∏_{i<j} e(x i - x j) dμ(x)`, the integral over `N`
  particles in the presence of particles fixed at the positions `y`
- `configIntegral`: the configuration integral `Q_N`

## Main results
- `insertion_succ`: one particle is split off
- `integral_sum_mul_weight`, `integral_sum_pair_mul_weight`: integrals of one-body and two-body
  sums are integrals over one and two fixed particles

## References
- J. E. Mayer, *The Statistical Mechanics of Condensing Systems. I*, J. Chem. Phys. **5**, 67
  (1937)
- D. Ruelle, *Correlation functions of classical gases*, Ann. Phys. **25**, 109 (1963)
-/

@[expose] public section

open MeasureTheory Finset PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.Fluids

variable {X : Type*} [AddCommGroup X] {e : X → ℝ} {N n : ℕ}

/-- The Boltzmann weight `∏_{i<j} e(x i - x j)` of the configuration `x`. -/
def boltzmannWeight (e : X → ℝ) (x : Fin N → X) : ℝ :=
  ∏ i, ∏ j ∈ Ioi i, e (x i - x j)

/-- The factor `∏_{k,i} e(y k - x i)` of the interaction of the particles at `x` with particles
fixed at `y`. -/
def insertionWeight (e : X → ℝ) (y : Fin n → X) (x : Fin N → X) : ℝ :=
  ∏ k, ∏ i, e (y k - x i)

@[simp]
theorem boltzmannWeight_zero (e : X → ℝ) (x : Fin 0 → X) : boltzmannWeight e x = 1 := by
  simp [boltzmannWeight]

@[simp]
theorem insertionWeight_zero_fixed (e : X → ℝ) (y : Fin 0 → X) (x : Fin N → X) :
    insertionWeight e y x = 1 := by
  simp [insertionWeight]

theorem boltzmannWeight_cons (e : X → ℝ) (t : X) (x : Fin N → X) :
    boltzmannWeight e (Fin.cons t x : Fin (N + 1) → X)
      = (∏ i, e (t - x i)) * boltzmannWeight e x := by
  simp [boltzmannWeight, Fin.prod_univ_succ (n := N), Fin.prod_Ioi_succ]

theorem insertionWeight_one (e : X → ℝ) (t : X) (x : Fin N → X) :
    insertionWeight e ![t] x = ∏ i, e (t - x i) := by
  simp [insertionWeight]

/-- One of the particles joins the fixed ones. -/
theorem insertionWeight_mul_weight_cons (e : X → ℝ) (y : Fin n → X) (t : X) (x : Fin N → X) :
    insertionWeight e y (Fin.cons t x : Fin (N + 1) → X)
        * boltzmannWeight e (Fin.cons t x : Fin (N + 1) → X)
      = (∏ k, e (y k - t)) * (insertionWeight e (Fin.cons t y : Fin (n + 1) → X) x
          * boltzmannWeight e x) := by
  have h1 : insertionWeight e y (Fin.cons t x : Fin (N + 1) → X)
      = (∏ k, e (y k - t)) * insertionWeight e y x := by
    simp [insertionWeight, Fin.prod_univ_succ (n := N), prod_mul_distrib]
  have h2 : insertionWeight e (Fin.cons t y : Fin (n + 1) → X) x
      = (∏ i, e (t - x i)) * insertionWeight e y x := by
    simp [insertionWeight, Fin.prod_univ_succ (n := n)]
  rw [h1, h2, boltzmannWeight_cons]
  ring

theorem boltzmannWeight_nonneg (h : ∀ t, 0 ≤ e t) (x : Fin N → X) : 0 ≤ boltzmannWeight e x :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => h _

theorem insertionWeight_nonneg (h : ∀ t, 0 ≤ e t) (y : Fin n → X) (x : Fin N → X) :
    0 ≤ insertionWeight e y x :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => h _

/-- The square of the weight is the product over all ordered pairs of different particles. -/
private theorem weight_sq (he : ∀ t, e (-t) = e t) (x : Fin N → X) :
    boltzmannWeight e x ^ 2 = ∏ i, ∏ j ∈ univ.erase i, e (x i - x j) := by
  have h1 : ∀ i : Fin N, ∏ j ∈ univ.erase i, e (x i - x j)
      = (∏ j ∈ Ioi i, e (x i - x j)) * ∏ j ∈ Iio i, e (x i - x j) := by
    intro i
    rw [← prod_union (disjoint_left.2 fun j h1 h2 =>
      lt_asymm (mem_Ioi.1 h1) (mem_Iio.1 h2))]
    congr 1
    ext j
    simp [lt_or_lt_iff_ne, ne_comm]
  have h2 : ∏ i : Fin N, ∏ j ∈ Iio i, e (x i - x j) = boltzmannWeight e x := by
    unfold boltzmannWeight
    rw [prod_comm' (s' := fun j => Ioi j) (t' := univ) (fun i j => by simp)]
    exact prod_congr rfl fun j _ => prod_congr rfl fun i _ => by rw [← neg_sub, he]
  simp only [h1, prod_mul_distrib, h2]
  rw [sq, boltzmannWeight]

/-- The weight does not depend on the numbering of the particles. -/
theorem boltzmannWeight_comp_perm (h0 : ∀ t, 0 ≤ e t) (he : ∀ t, e (-t) = e t)
    (x : Fin N → X) (σ : Equiv.Perm (Fin N)) :
    boltzmannWeight e (x ∘ σ) = boltzmannWeight e x := by
  refine (pow_left_inj₀ (boltzmannWeight_nonneg h0 _) (boltzmannWeight_nonneg h0 _)
    two_ne_zero).1 ?_
  rw [weight_sq he, weight_sq he]
  refine Fintype.prod_equiv σ _ _ fun i => ?_
  refine prod_equiv σ (fun j => ?_) fun j _ => rfl
  simp [σ.injective.eq_iff]

/-! ### Stable interactions -/

variable [MeasurableSpace X]

/-- A **stable Boltzmann factor**: `e(t) = exp (-β u(t))` is measurable, even and nonnegative, and
the potential energy of `N` particles is at least `-b N/β`. -/
structure IsStableFactor (e : X → ℝ) (b : ℝ) : Prop where
  measurable : Measurable e
  nonneg : ∀ t, 0 ≤ e t
  even : ∀ t, e (-t) = e t
  weight_le : ∀ (N : ℕ) (x : Fin N → X), boltzmannWeight e x ≤ Real.exp (b * N)

variable {b : ℝ}

/-- A repulsive interaction, `0 ≤ e ≤ 1`, is stable with `b = 0`. -/
theorem isStableFactor_of_le_one (hm : Measurable e) (h0 : ∀ t, 0 ≤ e t) (he : ∀ t, e (-t) = e t)
    (h1 : ∀ t, e t ≤ 1) : IsStableFactor e 0 where
  measurable := hm
  nonneg := h0
  even := he
  weight_le N x := by
    rw [zero_mul, Real.exp_zero]
    exact prod_le_one₀ (fun _ _ => prod_nonneg fun _ _ => h0 _) fun _ _ =>
      prod_le_one₀ (fun _ _ => h0 _) fun _ _ => h1 _

/-- A stable Boltzmann factor is bounded: stability of two particles. -/
theorem IsStableFactor.le_exp (h : IsStableFactor e b) (t : X) : e t ≤ Real.exp (b * 2) := by
  have := h.weight_le 2 ![t, 0]
  simpa [boltzmannWeight, Fin.prod_univ_two, show Ioi (0 : Fin 2) = {1} by decide,
    show Ioi (1 : Fin 2) = ∅ by decide] using this

theorem IsStableFactor.insertionWeight_le (h : IsStableFactor e b) (y : Fin n → X)
    (x : Fin N → X) : insertionWeight e y x ≤ Real.exp (b * 2) ^ (n * N) := by
  calc insertionWeight e y x ≤ ∏ _k : Fin n, ∏ _i : Fin N, Real.exp (b * 2) :=
        prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => h.nonneg _) fun _ _ =>
          prod_le_prod₀ (fun _ _ => h.nonneg _) fun _ _ => h.le_exp _
    _ = Real.exp (b * 2) ^ (n * N) := by
        simp [← pow_mul, mul_comm N]

variable [MeasurableSub₂ X]

theorem IsStableFactor.measurable_weight (h : IsStableFactor e b) :
    Measurable fun x : Fin N → X => boltzmannWeight e x := by
  refine Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun j _ => ?_
  exact h.measurable.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))

theorem IsStableFactor.measurable_insertionWeight (h : IsStableFactor e b) :
    Measurable fun p : (Fin n → X) × (Fin N → X) => insertionWeight e p.1 p.2 := by
  refine Finset.measurable_prod _ fun k _ => Finset.measurable_prod _ fun i _ => ?_
  exact h.measurable.comp (((measurable_pi_apply k).comp measurable_fst).sub
    ((measurable_pi_apply i).comp measurable_snd))

/-! ### Integrals over the positions -/

variable (μ : Measure X)

/-- The integral over the positions of `N` particles in the presence of particles fixed at `y`. -/
noncomputable def insertion (e : X → ℝ) (N : ℕ) (y : Fin n → X) : ℝ :=
  ∫ x, insertionWeight e y x * boltzmannWeight e x ∂(Measure.pi fun _ : Fin N => μ)

/-- The **configuration integral** `Q_N = ∫ ∏_{i<j} e(x i - x j) dμ(x)`. -/
noncomputable def configIntegral (e : X → ℝ) (N : ℕ) : ℝ :=
  ∫ x, boltzmannWeight e x ∂(Measure.pi fun _ : Fin N => μ)

variable {μ}

omit [MeasurableSub₂ X] in
theorem insertion_fin_zero (e : X → ℝ) (N : ℕ) (y : Fin 0 → X) :
    insertion μ e N y = configIntegral μ e N := by
  simp [insertion, configIntegral]

omit [MeasurableSub₂ X] in
theorem insertion_nonneg (h : ∀ t, 0 ≤ e t) (y : Fin n → X) : 0 ≤ insertion μ e N y :=
  integral_nonneg fun x => mul_nonneg (insertionWeight_nonneg h y x) (boltzmannWeight_nonneg h x)

omit [MeasurableSub₂ X] in
theorem configIntegral_nonneg (h : ∀ t, 0 ≤ e t) : 0 ≤ configIntegral μ e N :=
  integral_nonneg fun x => boltzmannWeight_nonneg h x

omit [MeasurableSub₂ X] in
theorem configIntegral_zero [SigmaFinite μ] (e : X → ℝ) : configIntegral μ e 0 = 1 := by
  simp [configIntegral, Measure.real]

variable [IsFiniteMeasure μ]

theorem IsStableFactor.integrable_weight (h : IsStableFactor e b) :
    Integrable (fun x : Fin N → X => boltzmannWeight e x) (Measure.pi fun _ => μ) := by
  refine .of_bound h.measurable_weight.aestronglyMeasurable (Real.exp (b * N))
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (boltzmannWeight_nonneg h.nonneg _)]
  exact h.weight_le N x

theorem IsStableFactor.integrable_insertion (h : IsStableFactor e b) (y : Fin n → X) :
    Integrable (fun x : Fin N → X => insertionWeight e y x * boltzmannWeight e x)
      (Measure.pi fun _ => μ) := by
  have hm : Measurable fun x : Fin N → X => insertionWeight e y x :=
    h.measurable_insertionWeight.comp (measurable_const.prodMk measurable_id)
  refine h.integrable_weight.bdd_mul (c := Real.exp (b * 2) ^ (n * N)) hm.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (insertionWeight_nonneg h.nonneg _ _)]
  exact h.insertionWeight_le y x

theorem IsStableFactor.insertion_le (h : IsStableFactor e b) (y : Fin n → X) :
    insertion μ e N y
      ≤ Real.exp (b * 2) ^ (n * N) * (Real.exp (b * N) * μ.real Set.univ ^ N) := by
  have hc : (Measure.pi fun _ : Fin N => μ).real Set.univ = μ.real Set.univ ^ N := by
    simp [Measure.real, Measure.pi_univ]
  refine (integral_mono (h.integrable_insertion y)
    (integrable_const (Real.exp (b * 2) ^ (n * N) * Real.exp (b * N))) fun x => ?_).trans_eq ?_
  · exact mul_le_mul (h.insertionWeight_le y x) (h.weight_le N x)
      (boltzmannWeight_nonneg h.nonneg _) (by positivity)
  · rw [integral_const, hc, smul_eq_mul]
    ring

/-- `insertion` depends measurably on the fixed positions. -/
theorem IsStableFactor.measurable_insertion (h : IsStableFactor e b) :
    Measurable fun y : Fin n → X => insertion μ e N y := by
  refine (StronglyMeasurable.integral_prod_right' (f := fun p : (Fin n → X) × (Fin N → X) =>
    insertionWeight e p.1 p.2 * boltzmannWeight e p.2) ?_).measurable
  exact (h.measurable_insertionWeight.mul
    (h.measurable_weight.comp measurable_snd)).stronglyMeasurable

/-- **One particle is split off**: it joins the fixed ones. -/
theorem IsStableFactor.insertion_succ (h : IsStableFactor e b) (y : Fin n → X) :
    insertion μ e (N + 1) y
      = ∫ t, (∏ k, e (y k - t)) * insertion μ e N (Fin.cons t y : Fin (n + 1) → X) ∂μ := by
  rw [insertion, integral_pi_fin_cons (h.integrable_insertion y)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [insertionWeight_mul_weight_cons, integral_const_mul, insertion]

/-- `Q_{N+1} = ∫ (integral over N particles in the presence of one at t) dt`. -/
theorem IsStableFactor.configIntegral_succ (h : IsStableFactor e b) :
    configIntegral μ e (N + 1) = ∫ t, insertion μ e N ![t] ∂μ := by
  rw [← insertion_fin_zero e (N + 1) ![], h.insertion_succ]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [Fin.prod_univ_zero, one_mul]
  rfl

/-! ### One-body and two-body sums -/

omit [MeasurableSub₂ X] in
/-- The integral of a function of one particle does not depend on which particle it is. -/
private theorem integral_apply_mul_weight (h : IsStableFactor e b) (g : X → ℝ) (i : Fin (N + 1)) :
    ∫ x, g (x i) * boltzmannWeight e x ∂(Measure.pi fun _ : Fin (N + 1) => μ)
      = ∫ x, g (x 0) * boltzmannWeight e x ∂(Measure.pi fun _ : Fin (N + 1) => μ) := by
  rw [← integral_pi_comp_perm (Equiv.swap 0 i)
    fun x => g (x 0) * boltzmannWeight e x]
  simp only [boltzmannWeight_comp_perm h.nonneg h.even, Function.comp_apply, Equiv.swap_apply_left]

private theorem integrable_apply_mul_weight (h : IsStableFactor e b) {g : X → ℝ}
    (hg : Measurable g) {M : ℝ} (hM : ∀ t, |g t| ≤ M) (i : Fin N) :
    Integrable (fun x => g (x i) * boltzmannWeight e x) (Measure.pi fun _ : Fin N => μ) :=
  h.integrable_weight.bdd_mul (hg.comp (measurable_pi_apply i)).aestronglyMeasurable
    (ae_of_all _ fun x => hM (x i))

/-- **One-body sums**: `∫ ∑ g(x i) w(x) = (N+1) ∫ g(t) (integral with one particle at t) dt`. -/
theorem integral_sum_mul_weight (h : IsStableFactor e b) {g : X → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ t, |g t| ≤ M) :
    ∫ x, (∑ i, g (x i)) * boltzmannWeight e x ∂(Measure.pi fun _ : Fin (N + 1) => μ)
      = (N + 1) * ∫ t, g t * insertion μ e N ![t] ∂μ := by
  have h0 : ∫ x, g (x 0) * boltzmannWeight e x ∂(Measure.pi fun _ : Fin (N + 1) => μ)
      = ∫ t, g t * insertion μ e N ![t] ∂μ := by
    rw [integral_pi_fin_cons (integrable_apply_mul_weight h hg hM 0)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [Fin.cons_zero, boltzmannWeight_cons, ← insertionWeight_one, integral_const_mul,
      insertion]
  simp only [sum_mul]
  rw [integral_finsetSum _ fun i _ => integrable_apply_mul_weight h hg hM i,
    sum_congr rfl fun i _ => integral_apply_mul_weight h g i, h0, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]

omit [MeasurableSub₂ X] in
/-- Any two different particles can be numbered `0` and `1`. -/
private theorem integral_apply_two_mul_weight (h : IsStableFactor e b) (g : X → X → ℝ)
    {i j : Fin (N + 2)} (hij : i ≠ j) :
    ∫ x, g (x i) (x j) * boltzmannWeight e x ∂(Measure.pi fun _ : Fin (N + 2) => μ)
      = ∫ x, g (x 0) (x 1) * boltzmannWeight e x ∂(Measure.pi fun _ : Fin (N + 2) => μ) := by
  set j' := Equiv.swap 0 i j with hj'
  have hj0 : j' ≠ 0 := fun h0 => hij <| by
    have := congrArg (Equiv.swap 0 i) h0
    simpa [hj'] using this.symm
  set σ : Equiv.Perm (Fin (N + 2)) := (Equiv.swap 1 j').trans (Equiv.swap 0 i) with hσ
  have h0 : σ 0 = i := by
    rw [hσ, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne zero_ne_one hj0.symm,
      Equiv.swap_apply_left]
  have h1 : σ 1 = j := by
    rw [hσ, Equiv.trans_apply, Equiv.swap_apply_left, hj', Equiv.swap_apply_self]
  rw [← integral_pi_comp_perm σ fun x => g (x 0) (x 1) * boltzmannWeight e x]
  simp only [boltzmannWeight_comp_perm h.nonneg h.even, Function.comp_apply, h0, h1]

/-- **Two-body sums**: for a function `g` of two positions with `g(t, s) e(t - s)` bounded, the
integral of `∑_{i ≠ j} g(x i, x j)` is `(N+2)(N+1)` times the integral over two fixed
particles. -/
theorem integral_sum_pair_mul_weight (h : IsStableFactor e b) {g : X → X → ℝ}
    (hg : Measurable fun p : X × X => g p.1 p.2) {M : ℝ} (hM : ∀ t s, |g t s| * e (t - s) ≤ M) :
    ∫ x, (∑ i, ∑ j ∈ univ.erase i, g (x i) (x j)) * boltzmannWeight e x
        ∂(Measure.pi fun _ : Fin (N + 2) => μ)
      = (N + 2) * (N + 1)
        * ∫ t, ∫ s, g t s * e (t - s) * insertion μ e N ![s, t] ∂μ ∂μ := by
  have hM0 : 0 ≤ M := (mul_nonneg (abs_nonneg _) (h.nonneg _)).trans (hM 0 0)
  -- the weight contains the factor `e (x i - x j)`, which bounds `g`
  have hint : ∀ i j : Fin (N + 2), i ≠ j → Integrable
      (fun x => g (x i) (x j) * boltzmannWeight e x) (Measure.pi fun _ => μ) := by
    have key : Integrable (fun x : Fin (N + 2) → X => g (x 0) (x 1) * boltzmannWeight e x)
        (Measure.pi fun _ => μ) := by
      set w' : (Fin (N + 2) → X) → ℝ := fun x =>
        (∏ i : Fin N, e (x 0 - x i.succ.succ)) * (∏ i : Fin N, e (x 1 - x i.succ.succ))
          * boltzmannWeight e (fun i : Fin N => x i.succ.succ) with hw'
      have hsplit : ∀ x : Fin (N + 2) → X, boltzmannWeight e x = e (x 0 - x 1) * w' x := by
        intro x
        conv_lhs => rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail (Fin.tail x)]
        rw [boltzmannWeight_cons, boltzmannWeight_cons, Fin.prod_univ_succ]
        simp only [hw', Fin.cons_zero, Fin.cons_succ, Fin.tail_def, Fin.succ_zero_eq_one]
        ring
      have hm : Measurable fun x : Fin (N + 2) → X => g (x 0) (x 1) * boltzmannWeight e x :=
        (hg.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))).mul h.measurable_weight
      refine .of_bound hm.aestronglyMeasurable
        (M * (Real.exp (b * 2) ^ N * Real.exp (b * 2) ^ N * Real.exp (b * N)))
        (ae_of_all _ fun x => ?_)
      have hp : ∀ t : X, ∏ i : Fin N, e (t - x i.succ.succ) ≤ Real.exp (b * 2) ^ N := fun t => by
        refine (prod_le_prod₀ (fun _ _ => h.nonneg _) fun _ _ => h.le_exp _).trans_eq ?_
        simp
      have hp0 : ∀ t : X, 0 ≤ ∏ i : Fin N, e (t - x i.succ.succ) := fun t =>
        prod_nonneg fun _ _ => h.nonneg _
      have hw0 : 0 ≤ w' x :=
        mul_nonneg (mul_nonneg (hp0 _) (hp0 _)) (boltzmannWeight_nonneg h.nonneg _)
      rw [hsplit x, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (h.nonneg _),
        abs_of_nonneg hw0, ← mul_assoc]
      refine mul_le_mul (hM _ _) ?_ hw0 hM0
      exact mul_le_mul (mul_le_mul (hp _) (hp _) (hp0 _) (by positivity)) (h.weight_le _ _)
        (boltzmannWeight_nonneg h.nonneg _) (by positivity)
    intro i j hij
    -- by symmetry the same holds for every pair
    set j' := Equiv.swap 0 i j with hj'
    have hj0 : j' ≠ 0 := fun h0 => hij <| by
      have := congrArg (Equiv.swap 0 i) h0
      simpa [hj'] using this.symm
    set σ : Equiv.Perm (Fin (N + 2)) := (Equiv.swap 1 j').trans (Equiv.swap 0 i) with hσ
    have h0 : σ 0 = i := by
      rw [hσ, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne zero_ne_one hj0.symm,
        Equiv.swap_apply_left]
    have h1 : σ 1 = j := by
      rw [hσ, Equiv.trans_apply, Equiv.swap_apply_left, hj', Equiv.swap_apply_self]
    have hmp := measurePreserving_piCongrLeft (α := fun _ : Fin (N + 2) => X) (fun _ => μ) σ.symm
    refine (hmp.integrable_comp_of_integrable key).congr (ae_of_all _ fun x => ?_)
    have hx : (MeasurableEquiv.piCongrLeft (fun _ => X) σ.symm) x = x ∘ σ := by
      funext k
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      simp
    simp only [Function.comp_apply, hx, boltzmannWeight_comp_perm h.nonneg h.even, h0, h1]
  have h01 : ∫ x, g (x 0) (x 1) * boltzmannWeight e x ∂(Measure.pi fun _ : Fin (N + 2) => μ)
      = ∫ t, ∫ s, g t s * e (t - s) * insertion μ e N ![s, t] ∂μ ∂μ := by
    rw [integral_pi_fin_cons (hint 0 1 zero_ne_one)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have hi : Integrable (fun x : Fin (N + 1) → X =>
        g t (x 0) * (insertionWeight e ![t] x * boltzmannWeight e x)) (Measure.pi fun _ => μ) := by
      have hm : Measurable fun x : Fin (N + 1) → X =>
          g t (x 0) * (insertionWeight e ![t] x * boltzmannWeight e x) :=
        (hg.comp (measurable_const.prodMk (measurable_pi_apply 0))).mul
          ((h.measurable_insertionWeight.comp (measurable_const.prodMk measurable_id)).mul
            h.measurable_weight)
      refine .of_bound hm.aestronglyMeasurable
        (M * (Real.exp (b * 2) ^ N * Real.exp (b * (N + 1 : ℕ)))) (ae_of_all _ fun x => ?_)
      have hsplit : insertionWeight e ![t] x
          = e (t - x 0) * ∏ i : Fin N, e (t - x i.succ) := by
        rw [insertionWeight_one, Fin.prod_univ_succ]
      have hp : ∏ i : Fin N, e (t - x i.succ) ≤ Real.exp (b * 2) ^ N := by
        refine (prod_le_prod₀ (fun _ _ => h.nonneg _) fun _ _ => h.le_exp _).trans_eq ?_
        simp
      have hp0 : 0 ≤ ∏ i : Fin N, e (t - x i.succ) := prod_nonneg fun _ _ => h.nonneg _
      have hw0 := boltzmannWeight_nonneg h.nonneg x
      rw [hsplit, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (h.nonneg _),
        abs_of_nonneg hp0, abs_of_nonneg hw0, ← mul_assoc, ← mul_assoc,
        mul_assoc (|g t (x 0)| * e (t - x 0))]
      exact mul_le_mul (hM _ _) (mul_le_mul hp (h.weight_le _ _) hw0 (by positivity))
        (mul_nonneg hp0 hw0) hM0
    have hcons : ∀ x : Fin (N + 1) → X,
        g ((Fin.cons t x : Fin (N + 2) → X) 0) ((Fin.cons t x : Fin (N + 2) → X) 1)
            * boltzmannWeight e (Fin.cons t x : Fin (N + 2) → X)
          = g t (x 0) * (insertionWeight e ![t] x * boltzmannWeight e x) := fun x => by
      rw [boltzmannWeight_cons, insertionWeight_one, Fin.cons_zero, ← Fin.succ_zero_eq_one,
        Fin.cons_succ]
    simp only [hcons]
    rw [integral_pi_fin_cons hi]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    have hcons' : ∀ x : Fin N → X,
        g t ((Fin.cons s x : Fin (N + 1) → X) 0)
            * (insertionWeight e ![t] (Fin.cons s x : Fin (N + 1) → X)
              * boltzmannWeight e (Fin.cons s x : Fin (N + 1) → X))
          = g t s * e (t - s) * (insertionWeight e ![s, t] x * boltzmannWeight e x) := fun x => by
      have hst : (Fin.cons s ![t] : Fin 2 → X) = ![s, t] := rfl
      rw [insertionWeight_mul_weight_cons, Fin.cons_zero, hst, Fin.prod_univ_one,
        Matrix.cons_val_zero, mul_assoc]
    simp only [hcons', integral_const_mul, insertion]
  simp only [sum_mul]
  have hi : ∀ i : Fin (N + 2), ∀ j ∈ univ.erase i,
      Integrable (fun x => g (x i) (x j) * boltzmannWeight e x) (Measure.pi fun _ => μ) :=
    fun i j hj => hint i j (ne_of_mem_erase hj).symm
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ (hi i)]
  have hv : ∀ i : Fin (N + 2),
      ∫ x, ∑ j ∈ univ.erase i, g (x i) (x j) * boltzmannWeight e x ∂(Measure.pi fun _ => μ)
        = (N + 1) * ∫ t, ∫ s, g t s * e (t - s) * insertion μ e N ![s, t] ∂μ ∂μ := by
    intro i
    rw [integral_finsetSum _ (hi i), sum_congr rfl fun j hj =>
      (integral_apply_two_mul_weight h g (ne_of_mem_erase hj).symm), h01, sum_const,
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast [Nat.add_sub_cancel]
    ring
  simp only [hv, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end PhysicsMath.StatisticalMechanics.Fluids
