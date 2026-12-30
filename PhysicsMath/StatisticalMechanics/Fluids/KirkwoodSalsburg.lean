module

public import Mathlib.Data.Nat.Choose.Cast
public import PhysicsMath.Mathematics.FinConsIntegral
public import PhysicsMath.StatisticalMechanics.Fluids.GrandCanonical

/-!
# The Kirkwood–Salsburg equations of a repulsive gas

The correlation functions `ρ_n` of a gas in the grand canonical state satisfy the linear equations

`ρ_{n+1}(t, y) = z ∏_k e(t - y_k) ∑_m (1/m!) ∫ ∏_{i ≤ m} f(t - s_i) ρ_{m+n}(s, y) dμ^m(s)`,

with `f = e - 1` and `ρ_0 = 1`. For a repulsive interaction with
`C = sup_t ∫ |f(t - s)| dμ(s)` and `z C e < 1` they have exactly one bounded solution, and the
bound on it does not depend on the volume (Ruelle). Everything is exact.

## Physical assumptions
- A repulsive pair interaction: `0 ≤ e ≤ 1`, `e` even and measurable (an input that describes
  the system).
- The grand canonical weights `z^N Q_N/N!`.

## Main results
- `isKirkwoodSalsburg_correlationDensity`: the correlation functions of the finite system solve
  the equations
- `IsKirkwoodSalsburg.eq_of_bounded`: there is at most one bounded solution, also in infinite
  volume
- `existsUnique_kirkwoodSalsburg`: exactly one in a finite volume, with `|ρ_n| ≤ C⁻ⁿ`

## Not covered
The expansion of `ρ_n` in powers of `z` and the analyticity of the pressure; the existence of
the solution and the limit of the correlation functions in infinite volume.

## References
- D. Ruelle, *Correlation functions of classical gases*, Ann. Phys. **25**, 109 (1963)
- J. Groeneveld, *Two theorems on classical many-particle systems*, Phys. Lett. **3**, 50 (1962)
-/

@[expose] public section

open MeasureTheory Finset Real PhysicsMath.Mathematics
open scoped Nat

namespace PhysicsMath.StatisticalMechanics.Fluids

variable {X : Type*} [AddCommGroup X] {e : X → ℝ} {k m n N : ℕ}

/-- The product `∏_i f(t - s_i)` of Mayer's functions `f = e - 1`. -/
def mayerProduct (e : X → ℝ) (t : X) (s : Fin k → X) : ℝ := ∏ i, (e (t - s i) - 1)

private theorem prod_Ioi_eq_prod_ite (i : Fin N) (g : Fin N → ℝ) :
    ∏ j ∈ Ioi i, g j = ∏ j, if i < j then g j else 1 := by
  rw [← prod_filter, filter_lt_eq_Ioi]

private theorem boltzmannWeight_append (e : X → ℝ) (s : Fin k → X) (x : Fin m → X) :
    boltzmannWeight e (Fin.append s x)
      = boltzmannWeight e s * insertionWeight e s x * boltzmannWeight e x := by
  have h1 : ∀ (a : Fin k) (b : Fin m), Fin.castAdd m a < Fin.natAdd k b := fun a b => by
    rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  have h2 : ∀ (a : Fin k) (b : Fin m), ¬Fin.natAdd k b < Fin.castAdd m a := fun a b =>
    (h1 a b).not_gt
  have h3 : ∀ a b : Fin k, Fin.castAdd m a < Fin.castAdd m b ↔ a < b := fun _ _ => Iff.rfl
  simp only [boltzmannWeight, insertionWeight, prod_Ioi_eq_prod_ite, Fin.prod_univ_add,
    Fin.append_left, Fin.append_right, h1, h2, h3, Fin.natAdd_lt_natAdd_iff, ite_true, ite_false,
    prod_const_one, prod_mul_distrib]
  ring

private theorem insertionWeight_append_fixed (e : X → ℝ) (s : Fin k → X) (y : Fin n → X)
    (x : Fin m → X) :
    insertionWeight e (Fin.append s y) x = insertionWeight e s x * insertionWeight e y x := by
  simp only [insertionWeight, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

private theorem insertionWeight_append (e : X → ℝ) (y : Fin n → X) (s : Fin k → X)
    (x : Fin m → X) :
    insertionWeight e y (Fin.append s x) = insertionWeight e y s * insertionWeight e y x := by
  simp only [insertionWeight, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    prod_mul_distrib]

private theorem insertionWeight_comm (he : ∀ t, e (-t) = e t) (s : Fin k → X) (y : Fin n → X) :
    insertionWeight e s y = insertionWeight e y s := by
  unfold insertionWeight
  rw [prod_comm]
  exact prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => by rw [← neg_sub, he]

private theorem insertionWeight_cons_fixed (e : X → ℝ) (t : X) (y : Fin n → X)
    (x : Fin m → X) :
    insertionWeight e (Fin.cons t y : Fin (n + 1) → X) x
      = (∏ i, e (t - x i)) * insertionWeight e y x := by
  simp [insertionWeight, Fin.prod_univ_succ (n := n)]

variable [MeasurableSpace X] {μ : Measure X} {C z ζ M : ℝ}

/-- The functions `ρ_n` solve the **Kirkwood–Salsburg equations** with the activity `z`, for
particles distributed with the measure `μ`. -/
structure IsKirkwoodSalsburg (μ : Measure X) (e : X → ℝ) (z : ℝ)
    (ρ : (n : ℕ) → (Fin n → X) → ℝ) : Prop where
  zero : ∀ y, ρ 0 y = 1
  measurable : ∀ n, Measurable (ρ n)
  eq : ∀ (n : ℕ) (t : X) (y : Fin n → X), ρ (n + 1) (Fin.cons t y)
    = z * (∏ i, e (t - y i))
      * ∑' m : ℕ, (m ! : ℝ)⁻¹ * ∫ s, mayerProduct e t s * ρ (m + n) (Fin.append s y)
          ∂(Measure.pi fun _ : Fin m => μ)

variable [MeasurableSub₂ X]

private theorem measurable_mayerProduct (hm : Measurable e) (t : X) :
    Measurable (mayerProduct e t : (Fin k → X) → ℝ) :=
  Finset.measurable_prod _ fun i _ =>
    (hm.comp (measurable_const.sub (measurable_pi_apply i))).sub_const 1

omit [AddCommGroup X] [MeasurableSub₂ X] in
private theorem measurable_append_left (y : Fin n → X) :
    Measurable fun s : Fin m → X => Fin.append s y := by
  refine Measurable.of_eval fun i => ?_
  induction i using Fin.addCases with
  | left a => simpa only [Fin.append_left] using measurable_pi_apply a
  | right b => simp only [Fin.append_right, measurable_const]

/-- A term of the series of the Kirkwood–Salsburg equations is bounded by `(C ζ)^m/m!`. -/
private theorem term_le [SigmaFinite μ] (hm : Measurable e)
    (hi : ∀ t, Integrable (fun s => e (t - s) - 1) μ) (hC : ∀ t, ∫ s, |e (t - s) - 1| ∂μ ≤ C)
    {ρ : (n : ℕ) → (Fin n → X) → ℝ} (hρ : ∀ n, Measurable (ρ n)) (hM : 0 ≤ M) (hζ : 0 ≤ ζ)
    (hb : ∀ n y, |ρ n y| ≤ M * ζ ^ n) (t : X) (y : Fin n → X) (m : ℕ) :
    Integrable (fun s => mayerProduct e t s * ρ (m + n) (Fin.append s y))
        (Measure.pi fun _ : Fin m => μ) ∧
      |(m ! : ℝ)⁻¹ * ∫ s, mayerProduct e t s * ρ (m + n) (Fin.append s y)
          ∂(Measure.pi fun _ : Fin m => μ)| ≤ (C * ζ) ^ m / m ! * (M * ζ ^ n) := by
  have hC0 : 0 ≤ C := (integral_nonneg fun _ => abs_nonneg _).trans (hC 0)
  have hf : Integrable (fun s : Fin m → X => ∏ i, |e (t - s i) - 1|)
      (Measure.pi fun _ : Fin m => μ) :=
    Integrable.fintype_prod (f := fun _ s => |e (t - s) - 1|) fun _ => (hi t).abs
  have hle : ∀ s : Fin m → X, ‖mayerProduct e t s * ρ (m + n) (Fin.append s y)‖
      ≤ (∏ i, |e (t - s i) - 1|) * (M * ζ ^ (m + n)) := fun s => by
    rw [norm_mul, mayerProduct, norm_prod]
    simp only [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb _ _) (prod_nonneg fun _ _ => abs_nonneg _)
  have hmeas : Measurable fun s : Fin m → X =>
      mayerProduct e t s * ρ (m + n) (Fin.append s y) :=
    (measurable_mayerProduct hm t).mul ((hρ _).comp (measurable_append_left y))
  have hI : Integrable (fun s => mayerProduct e t s * ρ (m + n) (Fin.append s y))
      (Measure.pi fun _ : Fin m => μ) :=
    (hf.mul_const _).mono' hmeas.aestronglyMeasurable (ae_of_all _ hle)
  refine ⟨hI, ?_⟩
  have h1 := norm_integral_le_of_norm_le (hf.mul_const (M * ζ ^ (m + n))) (ae_of_all _ hle)
  rw [integral_mul_const, integral_fintype_prod_eq_pow (ι := Fin m)
    (fun s => |e (t - s) - 1|), Fintype.card_fin, Real.norm_eq_abs] at h1
  have h2 : (∫ s, |e (t - s) - 1| ∂μ) ^ m ≤ C ^ m :=
    pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _) (hC t) m
  rw [abs_mul, abs_inv, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2
    (mul_nonneg hM (pow_nonneg hζ _)))) (by positivity)).trans_eq ?_
  rw [mul_pow, pow_add]
  ring

/-- **At most one bounded solution**: if `z e^{C ζ} < ζ`, two solutions of the Kirkwood–Salsburg
equations with `|ρ_n| ≤ M ζ^n` agree. The volume may be infinite. -/
theorem IsKirkwoodSalsburg.eq_of_bounded [SigmaFinite μ] {ρ₁ ρ₂ : (n : ℕ) → (Fin n → X) → ℝ}
    (h₁ : IsKirkwoodSalsburg μ e z ρ₁) (h₂ : IsKirkwoodSalsburg μ e z ρ₂) (hm : Measurable e)
    (h0 : ∀ t, 0 ≤ e t) (h1 : ∀ t, e t ≤ 1) (hi : ∀ t, Integrable (fun s => e (t - s) - 1) μ)
    (hC : ∀ t, ∫ s, |e (t - s) - 1| ∂μ ≤ C) (hz : 0 ≤ z) (hζ : 0 < ζ)
    (hq : z * exp (C * ζ) < ζ) {M₁ M₂ : ℝ} (hb₁ : ∀ n y, |ρ₁ n y| ≤ M₁ * ζ ^ n)
    (hb₂ : ∀ n y, |ρ₂ n y| ≤ M₂ * ζ ^ n) : ρ₁ = ρ₂ := by
  set q : ℝ := z * exp (C * ζ) / ζ with hqd
  have hq0 : 0 ≤ q := div_nonneg (mul_nonneg hz (exp_pos _).le) hζ.le
  have hq1 : q < 1 := (div_lt_one hζ).2 hq
  have hM : ∀ {ρ : (n : ℕ) → (Fin n → X) → ℝ} {M : ℝ}, (∀ n y, |ρ n y| ≤ M * ζ ^ n) →
      0 ≤ M := fun hb => by
    have := (abs_nonneg _).trans (hb 0 Fin.elim0)
    rwa [pow_zero, mul_one] at this
  set D := M₁ + M₂ with hD
  have hD0 : 0 ≤ D := add_nonneg (hM hb₁) (hM hb₂)
  set δ : (n : ℕ) → (Fin n → X) → ℝ := fun n y => ρ₁ n y - ρ₂ n y with hδ
  have hiter : ∀ j n y, |δ n y| ≤ D * q ^ j * ζ ^ n := by
    intro j
    induction j with
    | zero =>
      intro n y
      rw [pow_zero, mul_one, hD, add_mul]
      exact (abs_sub _ _).trans (add_le_add (hb₁ n y) (hb₂ n y))
    | succ j ih =>
      intro n y
      cases n with
      | zero =>
        simp only [hδ, h₁.zero, h₂.zero, sub_self, abs_zero]
        exact mul_nonneg (mul_nonneg hD0 (pow_nonneg hq0 _)) (pow_nonneg hζ.le _)
      | succ n =>
        rw [← Fin.cons_self_tail y]
        set t := y 0
        set y' := Fin.tail y
        have hδm : ∀ n, Measurable (δ n) := fun n => (h₁.measurable n).sub (h₂.measurable n)
        have hDj : 0 ≤ D * q ^ j := mul_nonneg hD0 (pow_nonneg hq0 _)
        have hT₁ := term_le hm hi hC h₁.measurable (hM hb₁) hζ.le hb₁ t y'
        have hT₂ := term_le hm hi hC h₂.measurable (hM hb₂) hζ.le hb₂ t y'
        have hTδ := term_le hm hi hC hδm hDj hζ.le ih t y'
        have hsum : ∀ {M : ℝ}, Summable fun m => (C * ζ) ^ m / (m ! : ℝ) * (M * ζ ^ n) :=
          (Real.summable_pow_div_factorial _).mul_right _
        have hs₁ := Summable.of_norm_bounded (hsum (M := M₁)) fun m => by
          rw [Real.norm_eq_abs]; exact (hT₁ m).2
        have hs₂ := Summable.of_norm_bounded (hsum (M := M₂)) fun m => by
          rw [Real.norm_eq_abs]; exact (hT₂ m).2
        have hsub : δ (n + 1) (Fin.cons t y') = z * (∏ i, e (t - y' i))
            * ∑' m : ℕ, (m ! : ℝ)⁻¹ * ∫ s, mayerProduct e t s * δ (m + n) (Fin.append s y')
                ∂(Measure.pi fun _ : Fin m => μ) := by
          simp only [hδ]
          rw [h₁.eq, h₂.eq, ← mul_sub, ← hs₁.tsum_sub hs₂]
          congr 1
          refine tsum_congr fun m => ?_
          rw [← mul_sub, ← integral_sub (hT₁ m).1 (hT₂ m).1]
          simp only [mul_sub]
        have hbound : ‖∑' m : ℕ, (m ! : ℝ)⁻¹ * ∫ s, mayerProduct e t s
              * δ (m + n) (Fin.append s y') ∂(Measure.pi fun _ : Fin m => μ)‖
            ≤ exp (C * ζ) * (D * q ^ j * ζ ^ n) := by
          have h3 : HasSum (fun m => (C * ζ) ^ m / (m ! : ℝ) * (D * q ^ j * ζ ^ n))
              (exp (C * ζ) * (D * q ^ j * ζ ^ n)) := by
            rw [Real.exp_eq_exp_ℝ]
            exact (NormedSpace.expSeries_div_hasSum_exp (C * ζ)).mul_right _
          exact tsum_of_norm_bounded h3 fun m => by rw [Real.norm_eq_abs]; exact (hTδ m).2
        have he0 : 0 ≤ ∏ i, e (t - y' i) := prod_nonneg fun _ _ => h0 _
        rw [hsub, abs_mul, abs_mul, abs_of_nonneg hz, abs_of_nonneg he0]
        refine (mul_le_mul (mul_le_of_le_one_right hz (prod_le_one₀ (fun _ _ => h0 _)
          fun _ _ => h1 _)) hbound (norm_nonneg _) hz).trans_eq ?_
        rw [hqd, pow_succ, pow_succ]
        field_simp
  funext n y
  have h : Filter.Tendsto (fun j => D * q ^ j * ζ ^ n) Filter.atTop (nhds (D * 0 * ζ ^ n)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul D).mul_const _
  rw [mul_zero, zero_mul] at h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' h fun j => hiter j n y))

/-! ### The correlation functions of the finite system -/

variable [IsFiniteMeasure μ]

private theorem integrable_weights (h : IsStableFactor e 0) (h1 : ∀ t, e t ≤ 1)
    (y : Fin n → X) :
    Integrable (fun x : Fin m → X => insertionWeight e y x * boltzmannWeight e x)
        (Measure.pi fun _ => μ) ∧
      ∀ x : Fin m → X, |insertionWeight e y x * boltzmannWeight e x| ≤ 1 := by
  have hb : ∀ x : Fin m → X, |insertionWeight e y x * boltzmannWeight e x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (mul_nonneg (insertionWeight_nonneg h.nonneg y x)
      (boltzmannWeight_nonneg h.nonneg x))]
    refine (mul_le_mul (?_ : _ ≤ (1 : ℝ)) (?_ : _ ≤ (1 : ℝ))
      (boltzmannWeight_nonneg h.nonneg x) zero_le_one).trans (one_mul 1).le
    · exact prod_le_one₀ (fun _ _ => prod_nonneg fun _ _ => h.nonneg _) fun _ _ =>
        prod_le_one₀ (fun _ _ => h.nonneg _) fun _ _ => h1 _
    · exact prod_le_one₀ (fun _ _ => prod_nonneg fun _ _ => h.nonneg _) fun _ _ =>
        prod_le_one₀ (fun _ _ => h.nonneg _) fun _ _ => h1 _
  refine ⟨.of_bound ?_ 1 (ae_of_all _ hb), hb⟩
  exact ((h.measurable_insertionWeight.comp (measurable_const.prodMk measurable_id)).mul
    h.measurable_weight).aestronglyMeasurable

omit [MeasurableSpace X] [MeasurableSub₂ X] in
private theorem abs_mayerProduct_le (h0 : ∀ t, 0 ≤ e t) (h1 : ∀ t, e t ≤ 1) (t : X)
    (s : Fin k → X) : |mayerProduct e t s| ≤ 1 := by
  rw [mayerProduct, abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ =>
    abs_le.2 ⟨by linarith [h0 (t - s ‹_›)], by linarith [h1 (t - s ‹_›)]⟩

/-- The integrand of the `k`-th term: `k` particles that interact with the one at `t`. -/
private noncomputable def expansionTerm (μ : Measure X) (e : X → ℝ) (t : X) (y : Fin n → X)
    (m : ℕ) (s : Fin k → X) : ℝ :=
  mayerProduct e t s * (insertionWeight e y s * boltzmannWeight e s)
    * insertion μ e m (Fin.append s y)

private theorem integrable_expansionTerm (h : IsStableFactor e 0) (h1 : ∀ t, e t ≤ 1) (t : X)
    (y : Fin n → X) (m : ℕ) :
    Integrable (expansionTerm μ e t y m : (Fin k → X) → ℝ) (Measure.pi fun _ => μ) ∧
      ∀ s : Fin k → X, |expansionTerm μ e t y m s|
        ≤ (Measure.pi fun _ : Fin m => μ).real Set.univ := by
  have hins : ∀ s : Fin k → X, |insertion μ e m (Fin.append s y)|
      ≤ (Measure.pi fun _ : Fin m => μ).real Set.univ := fun s => by
    have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin m => μ) (C := 1)
      (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans
        ((integrable_weights (μ := μ) h h1 (Fin.append s y)).2 x))
    rwa [one_mul] at this
  have hb : ∀ s : Fin k → X, |expansionTerm μ e t y m s|
      ≤ (Measure.pi fun _ : Fin m => μ).real Set.univ := fun s => by
    rw [expansionTerm, abs_mul, abs_mul]
    have h2 := mul_le_mul (abs_mayerProduct_le h.nonneg h1 t s)
      ((integrable_weights (μ := μ) h h1 y).2 s) (abs_nonneg _) zero_le_one
    rw [one_mul] at h2
    exact (mul_le_mul h2 (hins s) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine ⟨.of_bound ?_ _ (ae_of_all _ hb), hb⟩
  have hmi : Measurable fun s : Fin k → X => insertion μ e m (Fin.append s y) := by
    have : Measurable fun p : (Fin k → X) × (Fin m → X) =>
        insertionWeight e (Fin.append p.1 y) p.2 * boltzmannWeight e p.2 :=
      (h.measurable_insertionWeight.comp
        (((measurable_append_left y).comp measurable_fst).prodMk measurable_snd)).mul
        (h.measurable_weight.comp measurable_snd)
    exact this.stronglyMeasurable.integral_prod_right'.measurable
  exact (((measurable_mayerProduct h.measurable t).mul
    ((h.measurable_insertionWeight.comp (measurable_const.prodMk measurable_id)).mul
      h.measurable_weight)).mul hmi).aestronglyMeasurable

/-- The term with `k` chosen particles. -/
private theorem integral_prod_mayer (h : IsStableFactor e 0) (h1 : ∀ t, e t ≤ 1) (t : X)
    (y : Fin n → X) (hN : N = k + m) (S : Finset (Fin N)) (hS : S.card = k) :
    ∫ x, (∏ i ∈ S, (e (t - x i) - 1)) * (insertionWeight e y x * boltzmannWeight e x)
        ∂(Measure.pi fun _ : Fin N => μ)
      = ∫ s, expansionTerm μ e t y m s ∂(Measure.pi fun _ : Fin k => μ) := by
  subst hN
  set T : Finset (Fin (k + m)) := univ.map (Fin.castAddEmb m) with hT
  have hTS : T.card = S.card := by rw [hT, card_map, card_univ, Fintype.card_fin, hS]
  set σ : Equiv.Perm (Fin (k + m)) := (equivOfCardEq hTS).extendSubtype with hσ
  set G : (Fin (k + m) → X) → ℝ := fun x =>
    (∏ i ∈ T, (e (t - x i) - 1)) * (insertionWeight e y x * boltzmannWeight e x) with hG
  have hmem : ∀ i ∈ T, σ i ∈ S := fun i hi => by
    rw [hσ, Equiv.extendSubtype_apply_of_mem _ i hi]
    exact (equivOfCardEq hTS ⟨i, hi⟩).2
  have hperm : ∀ x : Fin (k + m) → X, G (x ∘ σ)
      = (∏ i ∈ S, (e (t - x i) - 1)) * (insertionWeight e y x * boltzmannWeight e x) := by
    intro x
    have h2 : insertionWeight e y (x ∘ σ) = insertionWeight e y x :=
      prod_congr rfl fun j _ => Equiv.prod_comp σ fun i => e (y j - x i)
    have h3 : ∏ i ∈ T, (e (t - (x ∘ σ) i) - 1) = ∏ i ∈ S, (e (t - x i) - 1) := by
      have himg : T.image σ = S := eq_of_subset_of_card_le
        (image_subset_iff.2 hmem) (by rw [card_image_of_injective _ σ.injective, hTS])
      rw [← himg, prod_image σ.injective.injOn]
      rfl
    simp only [hG, h2, h3, boltzmannWeight_comp_perm h.nonneg h.even]
  have hGi : Integrable G (Measure.pi fun _ => μ) := by
    refine (integrable_weights (μ := μ) h h1 y).1.bdd_mul (c := 1) ?_ (ae_of_all _ fun x => ?_)
    · exact (Finset.measurable_prod _ fun i _ => (h.measurable.comp
        (measurable_const.sub (measurable_pi_apply i))).sub_const 1).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ =>
        abs_le.2 ⟨by linarith [h.nonneg (t - x i)], by linarith [h1 (t - x i)]⟩
  simp only [← hperm]
  rw [integral_pi_comp_perm σ G, integral_pi_fin_append hGi]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  have h4 : ∀ x : Fin m → X, G (Fin.append s x)
      = mayerProduct e t s * (insertionWeight e y s * boltzmannWeight e s)
        * (insertionWeight e (Fin.append s y) x * boltzmannWeight e x) := fun x => by
    have h5 : ∏ i ∈ T, (e (t - Fin.append s x i) - 1) = mayerProduct e t s := by
      rw [hT, prod_map, mayerProduct]
      exact prod_congr rfl fun i _ => by rw [Fin.castAddEmb_apply, Fin.append_left]
    simp only [hG, h5, insertionWeight_append, boltzmannWeight_append,
      insertionWeight_append_fixed]
    ring
  simp only [h4]
  rw [integral_const_mul]
  rfl

/-- Mayer's expansion of the factors `e(t - x_i) = 1 + f(t - x_i)`. -/
private theorem insertion_cons (h : IsStableFactor e 0) (h1 : ∀ t, e t ≤ 1) (t : X)
    (y : Fin n → X) (N : ℕ) :
    insertion μ e N (Fin.cons t y : Fin (n + 1) → X)
      = ∑ k ∈ range (N + 1), (N.choose k : ℝ)
          * ∫ s, expansionTerm μ e t y (N - k) s ∂(Measure.pi fun _ : Fin k => μ) := by
  have h2 : ∀ x : Fin N → X,
      insertionWeight e (Fin.cons t y : Fin (n + 1) → X) x * boltzmannWeight e x
        = ∑ S ∈ (univ : Finset (Fin N)).powerset, (∏ i ∈ S, (e (t - x i) - 1))
          * (insertionWeight e y x * boltzmannWeight e x) := fun x => by
    have h3 : ∏ i, e (t - x i) = ∑ S ∈ (univ : Finset (Fin N)).powerset,
        ∏ i ∈ S, (e (t - x i) - 1) := by
      rw [← prod_add_one]
      exact prod_congr rfl fun i _ => (sub_add_cancel _ _).symm
    rw [insertionWeight_cons_fixed, mul_assoc, h3, sum_mul]
  have hint : ∀ S ∈ (univ : Finset (Fin N)).powerset, Integrable (fun x : Fin N → X =>
      (∏ i ∈ S, (e (t - x i) - 1)) * (insertionWeight e y x * boltzmannWeight e x))
      (Measure.pi fun _ => μ) := fun S _ => by
    refine (integrable_weights (μ := μ) h h1 y).1.bdd_mul (c := 1) ?_ (ae_of_all _ fun x => ?_)
    · exact (Finset.measurable_prod _ fun i _ => (h.measurable.comp
        (measurable_const.sub (measurable_pi_apply i))).sub_const 1).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ =>
        abs_le.2 ⟨by linarith [h.nonneg (t - x i)], by linarith [h1 (t - x i)]⟩
  have h4 : ∀ S ∈ (univ : Finset (Fin N)).powerset,
      ∫ x, (∏ i ∈ S, (e (t - x i) - 1)) * (insertionWeight e y x * boltzmannWeight e x)
          ∂(Measure.pi fun _ : Fin N => μ)
        = ∫ s, expansionTerm μ e t y (N - S.card) s
            ∂(Measure.pi fun _ : Fin S.card => μ) := fun S _ => by
    have hle : S.card ≤ N := (card_le_univ S).trans_eq (Fintype.card_fin N)
    exact integral_prod_mayer h h1 t y (Nat.add_sub_cancel' hle).symm S rfl
  rw [insertion, integral_congr_ae (ae_of_all _ h2), integral_finsetSum _ hint,
    sum_congr rfl h4, sum_powerset_apply_card (fun k =>
      ∫ s, expansionTerm μ e t y (N - k) s ∂(Measure.pi fun _ : Fin k => μ))]
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The expansion of the grand canonical sum with one more fixed particle. -/
private theorem grandSum_cons (h : IsStableFactor e 0) (h1 : ∀ t, e t ≤ 1) (hz : 0 ≤ z) (t : X)
    (y : Fin n → X) :
    grandSum μ e z (Fin.cons t y : Fin (n + 1) → X)
      = ∑' k : ℕ, (k ! : ℝ)⁻¹ * ∫ s, mayerProduct e t s
          * (insertionWeight e y s * boltzmannWeight e s * z ^ k
            * grandSum μ e z (Fin.append s y)) ∂(Measure.pi fun _ : Fin k => μ) := by
  set V := μ.real Set.univ with hV
  have hpi : ∀ m : ℕ, (Measure.pi fun _ : Fin m => μ).real Set.univ = V ^ m := fun m => by
    rw [measureReal_def, Measure.pi_univ, prod_const, card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, hV, measureReal_def]
  set T : ℕ × ℕ → ℝ := fun p => z ^ p.1 / p.1 ! * (z ^ p.2 / p.2 !)
    * ∫ s, expansionTerm μ e t y p.2 s ∂(Measure.pi fun _ : Fin p.1 => μ) with hT
  have hTb : ∀ p, ‖T p‖ ≤ (z * V) ^ p.1 / p.1 ! * ((z * V) ^ p.2 / p.2 !) := fun p => by
    have h2 := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin p.1 => μ)
      (ae_of_all _ fun s => (Real.norm_eq_abs _).le.trans
        ((integrable_expansionTerm (μ := μ) h h1 t y p.2).2 s))
    rw [hpi, hpi] at h2
    have h3 : (0 : ℝ) ≤ z ^ p.1 / p.1 ! * (z ^ p.2 / p.2 !) := by positivity
    rw [hT, norm_mul, Real.norm_of_nonneg h3]
    refine (mul_le_mul_of_nonneg_left h2 h3).trans_eq ?_
    rw [mul_pow, mul_pow]
    ring
  have hsT : Summable T := by
    have hV0 : 0 ≤ z * V := mul_nonneg hz measureReal_nonneg
    exact .of_norm_bounded ((Real.summable_pow_div_factorial (z * V)).mul_of_nonneg
      (Real.summable_pow_div_factorial (z * V)) (fun _ => by positivity)
      fun _ => by positivity) hTb
  -- the sum over the particle number is a double sum
  have h2 : ∀ N : ℕ, z ^ N / N ! * insertion μ e N (Fin.cons t y : Fin (n + 1) → X)
      = ∑ p ∈ antidiagonal N, T p := fun N => by
    rw [insertion_cons h h1, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have h3 : (N.choose k : ℝ) = N ! / (k ! * (N - k)!) := Nat.cast_choose ℝ hk'
    have h4 : z ^ N = z ^ k * z ^ (N - k) := (pow_mul_pow_sub z hk').symm
    have h5 : (N ! : ℝ) ≠ 0 := by positivity
    rw [hT, h3, h4]
    field_simp
  have h3 : grandSum μ e z (Fin.cons t y : Fin (n + 1) → X) = ∑' p, T p := by
    have h4 := (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).summable_iff.2 hsT
    rw [grandSum, ← (HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq T]
    refine Eq.trans ?_ (h4.tsum_sigma' fun _ => (hasSum_fintype _).summable).symm
    refine tsum_congr fun N => ?_
    rw [h2, tsum_fintype, ← sum_coe_sort (antidiagonal N) T]
    rfl
  rw [h3, hsT.tsum_prod]
  refine tsum_congr fun k => ?_
  have h4 : ∀ m : ℕ, T (k, m) = (k ! : ℝ)⁻¹
      * ∫ s, z ^ k * (z ^ m / m ! * expansionTerm μ e t y m s)
          ∂(Measure.pi fun _ : Fin k => μ) := fun m => by
    simp only [hT, integral_const_mul]
    ring
  simp only [h4]
  rw [tsum_mul_left]
  congr 1
  have hi : ∀ m : ℕ, Integrable (fun s : Fin k → X =>
      z ^ k * (z ^ m / m ! * expansionTerm μ e t y m s)) (Measure.pi fun _ => μ) := fun m =>
    ((integrable_expansionTerm h h1 t y m).1.const_mul _).const_mul _
  have hs : Summable fun m : ℕ => ∫ s, ‖z ^ k * (z ^ m / m ! * expansionTerm μ e t y m s)‖
      ∂(Measure.pi fun _ : Fin k => μ) := by
    refine .of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun m => ?_)
      (((Real.summable_pow_div_factorial (z * V)).mul_left (z ^ k)).mul_right (V ^ k))
    have h5 : ∀ s : Fin k → X, ‖z ^ k * (z ^ m / m ! * expansionTerm μ e t y m s)‖
        ≤ z ^ k * ((z * V) ^ m / m !) := fun s => by
      have h6 := (integrable_expansionTerm (μ := μ) h h1 t y m).2 s
      rw [hpi] at h6
      have h7 : (0 : ℝ) ≤ z ^ m / m ! := by positivity
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg hz k), Real.norm_of_nonneg h7]
      refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h6 h7).trans_eq ?_)
        (pow_nonneg hz k)
      rw [mul_pow]
      ring
    refine (integral_mono (hi m).norm (integrable_const _) h5).trans_eq ?_
    rw [integral_const, hpi, smul_eq_mul, mul_comm]
  rw [integral_tsum_of_summable_integral_norm hi hs]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  have h5 : ∀ m : ℕ, z ^ k * (z ^ m / m ! * expansionTerm μ e t y m s)
      = mayerProduct e t s * (insertionWeight e y s * boltzmannWeight e s * z ^ k)
        * (z ^ m / m ! * insertion μ e m (Fin.append s y)) := fun m => by
    rw [expansionTerm]
    ring
  simp only [h5]
  rw [tsum_mul_left, grandSum]
  ring

private theorem measurable_correlationDensity (h : IsStableFactor e 0) (z : ℝ) (n : ℕ) :
    Measurable (correlationDensity μ e z : (Fin n → X) → ℝ) :=
  ((h.measurable_weight.const_mul _).mul (h.measurable_grandSum z)).div_const _

/-- **The correlation functions of the finite system solve the Kirkwood–Salsburg equations.** -/
theorem isKirkwoodSalsburg_correlationDensity (hm : Measurable e) (h0 : ∀ t, 0 ≤ e t)
    (h1 : ∀ t, e t ≤ 1) (he : ∀ t, e (-t) = e t) (hz : 0 ≤ z) :
    IsKirkwoodSalsburg μ e z (fun _ y => correlationDensity μ e z y) := by
  have h : IsStableFactor e 0 := isStableFactor_of_le_one hm h0 he h1
  have hΞ : partitionSum μ e z ≠ 0 := (h.partitionSum_pos hz).ne'
  refine ⟨fun y => ?_, measurable_correlationDensity h z, fun n t y => ?_⟩
  · have h2 : grandSum μ e z y = partitionSum μ e z :=
      tsum_congr fun N => by rw [insertion_fin_zero]
    rw [correlationDensity, h2, pow_zero, boltzmannWeight_zero, one_mul, one_mul, div_self hΞ]
  have h2 : ∀ m : ℕ, ∫ s, mayerProduct e t s * correlationDensity μ e z (Fin.append s y)
        ∂(Measure.pi fun _ : Fin m => μ)
      = z ^ n * boltzmannWeight e y / partitionSum μ e z
        * ∫ s, mayerProduct e t s * (insertionWeight e y s * boltzmannWeight e s * z ^ m
            * grandSum μ e z (Fin.append s y)) ∂(Measure.pi fun _ : Fin m => μ) := fun m => by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    beta_reduce
    rw [correlationDensity, boltzmannWeight_append, insertionWeight_comm he s y, pow_add]
    ring
  simp only [h2, mul_left_comm (_ : ℝ)⁻¹]
  rw [tsum_mul_left, ← grandSum_cons h h1 hz, correlationDensity, boltzmannWeight_cons, pow_succ]
  ring

/-- **Existence and uniqueness** (Ruelle): for a repulsive gas with `z C e < 1`, where
`∫ |e(t - s) - 1| dμ(s) ≤ C`, the Kirkwood–Salsburg equations have exactly one bounded solution,
the correlation functions, and `|ρ_n| ≤ C⁻ⁿ` in every volume. -/
theorem existsUnique_kirkwoodSalsburg (hm : Measurable e) (h0 : ∀ t, 0 ≤ e t)
    (h1 : ∀ t, e t ≤ 1) (he : ∀ t, e (-t) = e t) (hC : ∀ t, ∫ s, |e (t - s) - 1| ∂μ ≤ C)
    (hC0 : 0 < C) (hz : 0 ≤ z) (hzC : z * C * exp 1 < 1) :
    ∃! ρ : (n : ℕ) → (Fin n → X) → ℝ,
      IsKirkwoodSalsburg μ e z ρ ∧ ∃ M, ∀ n y, |ρ n y| ≤ M * C⁻¹ ^ n := by
  have h : IsStableFactor e 0 := isStableFactor_of_le_one hm h0 he h1
  have hq : z * exp (C * C⁻¹) < C⁻¹ := by
    rw [mul_inv_cancel₀ hC0.ne', inv_eq_one_div, lt_div_iff₀ hC0, mul_right_comm]
    exact hzC
  have hzC' : z ≤ C⁻¹ := by
    refine le_trans ?_ hq.le
    exact le_mul_of_one_le_right hz (one_le_exp (mul_nonneg hC0.le (inv_nonneg.2 hC0.le)))
  have hb : ∀ (n : ℕ) (y : Fin n → X), |correlationDensity μ e z y| ≤ 1 * C⁻¹ ^ n := by
    intro n y
    have hΞ := h.partitionSum_pos (μ := μ) hz
    have hw : ∀ (N : ℕ) (x : Fin N → X), boltzmannWeight e x ≤ 1 := fun N x => by
      simpa using h.weight_le N x
    have hins : ∀ N, insertion μ e N y ≤ configIntegral μ e N := fun N => by
      refine integral_mono (integrable_weights h h1 y).1 h.integrable_weight fun x => ?_
      refine mul_le_of_le_one_left (boltzmannWeight_nonneg h0 x) ?_
      exact prod_le_one₀ (fun _ _ => prod_nonneg fun _ _ => h0 _) fun _ _ =>
        prod_le_one₀ (fun _ _ => h0 _) fun _ _ => h1 _
    have hg0 : 0 ≤ grandSum μ e z y :=
      tsum_nonneg fun N => mul_nonneg (by positivity) (insertion_nonneg h0 y)
    have hg1 : grandSum μ e z y ≤ partitionSum μ e z := by
      have hsZ := h.summable_partitionSum (μ := μ) z
      refine Summable.tsum_le_tsum (fun N => mul_le_mul_of_nonneg_left (hins N) (by positivity))
        (.of_nonneg_of_le (fun N => mul_nonneg (by positivity) (insertion_nonneg h0 y))
          (fun N => mul_le_mul_of_nonneg_left (hins N) (by positivity)) hsZ) hsZ
    have hw0 := boltzmannWeight_nonneg h0 y
    rw [one_mul, correlationDensity, abs_of_nonneg (div_nonneg
      (mul_nonneg (mul_nonneg (pow_nonneg hz _) hw0) hg0) hΞ.le), div_le_iff₀ hΞ]
    exact mul_le_mul ((mul_le_of_le_one_right (pow_nonneg hz _) (hw n y)).trans
      (pow_le_pow_left₀ hz hzC' n)) hg1 hg0 (pow_nonneg (inv_nonneg.2 hC0.le) _)
  have hsol := isKirkwoodSalsburg_correlationDensity (μ := μ) hm h0 h1 he hz
  refine ⟨_, ⟨hsol, 1, hb⟩, fun ρ ⟨hρ, M, hM⟩ => ?_⟩
  have hi : ∀ t, Integrable (fun s => e (t - s) - 1) μ := fun t => by
    refine .of_bound ((hm.comp (measurable_const.sub measurable_id)).sub_const
      1).aestronglyMeasurable 1 (ae_of_all _ fun s => ?_)
    exact abs_le.2 ⟨by linarith [h0 (t - s)], by linarith [h1 (t - s)]⟩
  exact hρ.eq_of_bounded hsol hm h0 h1 hi hC hz (inv_pos.2 hC0) hq hM hb

end PhysicsMath.StatisticalMechanics.Fluids
