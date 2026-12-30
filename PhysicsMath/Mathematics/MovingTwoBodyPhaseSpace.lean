module

public import Mathlib.MeasureTheory.Group.LIntegral
public import PhysicsMath.Mathematics.ThreeMomentumPhaseSpace

/-!
# The phase space of two particles with a given total momentum

With `Eᵢ(q) = √(|q|² + mᵢ²)`, a function of the total energy integrates against
`d³p/(4 E₁(p) E₂(P - p))` to a one-dimensional integral over the total energy `T`, with a weight
that depends on `T` and `P` only through the invariant mass squared `T² - |P|²`:

`∫ G(E₁ + E₂) d³p/(4E₁E₂) = (π/2) ∫_{√(|P|² + (m₁+m₂)²)}^∞ √λ(T² - |P|²)/(T² - |P|²) G(T) dT`,

`λ(s) = (s + m₁² - m₂²)² - 4 s m₁²`. Pure mathematics; no physical assumption is used.

## Main definitions
- `twoShellKallen m₁ m₂ s`: `λ(s, m₁², m₂²)`

## Main results
- `lintegral_two_shells`: the formula above, for every `P`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set Real
open scoped ENNReal

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- **Källén's function** `λ(s, m₁², m₂²) = (s + m₁² - m₂²)² - 4 s m₁²`. -/
def twoShellKallen (m₁ m₂ s : ℝ) : ℝ := (s + m₁ ^ 2 - m₂ ^ 2) ^ 2 - 4 * s * m₁ ^ 2

theorem twoShellKallen_eq (m₁ m₂ s : ℝ) :
    twoShellKallen m₁ m₂ s = (s - (m₁ + m₂) ^ 2) * (s - (m₁ - m₂) ^ 2) := by
  unfold twoShellKallen
  ring

@[fun_prop]
theorem continuous_twoShellKallen (m₁ m₂ : ℝ) : Continuous (twoShellKallen m₁ m₂) := by
  unfold twoShellKallen
  fun_prop

private theorem twoShellKallen_pos {m₁ m₂ s : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    (hs : (m₁ + m₂) ^ 2 < s) : 0 < twoShellKallen m₁ m₂ s := by
  have h : (m₁ - m₂) ^ 2 ≤ (m₁ + m₂) ^ 2 := by nlinarith [mul_nonneg h₁ h₂]
  rw [twoShellKallen_eq]
  exact mul_pos (sub_pos.2 hs) (sub_pos.2 (h.trans_lt hs))

/-! ### At rest -/

private theorem two_shells_rest {m₁ m₂ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) {G : ℝ → ℝ≥0∞} :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2)
        * (ENNReal.ofReal (4 * shellEnergy m₁ r * shellEnergy m₂ r)⁻¹
          * G (shellEnergy m₁ r + shellEnergy m₂ r))
      = ∫⁻ T in Ioi (m₁ + m₂), ENNReal.ofReal (√(twoShellKallen m₁ m₂ (T ^ 2)) / (8 * T ^ 2))
          * G T := by
  set S : ℝ → ℝ := fun r => shellEnergy m₁ r + shellEnergy m₂ r with hS
  set ρ : ℝ → ℝ := fun T => √(twoShellKallen m₁ m₂ (T ^ 2)) / (2 * T) with hρ
  have hS0 : ∀ r, 0 < r → 0 < S r := fun r hr =>
    add_pos (shellEnergy_pos _ hr) (shellEnergy_pos _ hr)
  -- the radius is recovered from the total energy
  have hinv : ∀ r, 0 < r → m₁ + m₂ < S r ∧ ρ (S r) = r := by
    intro r hr
    have e1 := shellEnergy_sq m₁ r
    have e2 := shellEnergy_sq m₂ r
    have l1 : m₁ < shellEnergy m₁ r := (pow_lt_pow_iff_left₀ h₁ (shellEnergy_nonneg _ _)
      two_ne_zero).1 (by rw [e1]; exact lt_add_of_pos_left _ (pow_pos hr 2))
    have l2 : m₂ < shellEnergy m₂ r := (pow_lt_pow_iff_left₀ h₂ (shellEnergy_nonneg _ _)
      two_ne_zero).1 (by rw [e2]; exact lt_add_of_pos_left _ (pow_pos hr 2))
    refine ⟨add_lt_add l1 l2, ?_⟩
    have hk : twoShellKallen m₁ m₂ (S r ^ 2) = (2 * r * S r) ^ 2 := by
      simp only [twoShellKallen, hS]
      set a := shellEnergy m₁ r
      set b := shellEnergy m₂ r
      have hm1 : m₁ ^ 2 = a ^ 2 - r ^ 2 := by rw [e1]; ring
      have hm2 : m₂ ^ 2 = b ^ 2 - r ^ 2 := by rw [e2]; ring
      rw [hm1, hm2]
      ring
    have h0 := hS0 r hr
    simp only [hρ]
    rw [hk, sqrt_sq (by positivity)]
    field_simp
  have himage : S '' Ioi 0 = Ioi (m₁ + m₂) := by
    refine Subset.antisymm (by
      rintro _ ⟨r, hr, rfl⟩
      exact (hinv r hr).1) fun T hT => ?_
    have hT' : m₁ + m₂ < T := hT
    have hT0 : 0 < T := (add_nonneg h₁ h₂).trans_lt hT'
    have hsq : (m₁ + m₂) ^ 2 < T ^ 2 := pow_lt_pow_left₀ hT' (add_nonneg h₁ h₂) two_ne_zero
    have hk := twoShellKallen_pos h₁ h₂ hsq
    have hr : 0 < ρ T := div_pos (sqrt_pos.2 hk) (by positivity)
    refine ⟨ρ T, hr, ?_⟩
    have hρ2 : ρ T ^ 2 = twoShellKallen m₁ m₂ (T ^ 2) / (4 * T ^ 2) := by
      simp only [hρ]
      rw [div_pow, sq_sqrt hk.le]
      ring
    have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 + b ^ 2 ≤ T ^ 2 → ∀ c,
        c = (T ^ 2 + a ^ 2 - b ^ 2) / (2 * T) →
        c ^ 2 = twoShellKallen a b (T ^ 2) / (4 * T ^ 2) + a ^ 2 ∧ 0 ≤ c := by
      intro a b _ _ hab c hc
      refine ⟨?_, hc ▸ div_nonneg (by nlinarith [sq_nonneg b]) (by positivity)⟩
      rw [hc, twoShellKallen]
      field_simp
      ring
    have hmm : m₁ ^ 2 + m₂ ^ 2 ≤ T ^ 2 := by nlinarith [mul_nonneg h₁ h₂]
    have hsymm : twoShellKallen m₂ m₁ (T ^ 2) = twoShellKallen m₁ m₂ (T ^ 2) := by
      unfold twoShellKallen
      ring
    obtain ⟨a2, a0⟩ := key m₁ m₂ h₁ h₂ hmm _ rfl
    obtain ⟨b2, b0⟩ := key m₂ m₁ h₂ h₁ (by rwa [add_comm]) _ rfl
    have ea : shellEnergy m₁ (ρ T) = (T ^ 2 + m₁ ^ 2 - m₂ ^ 2) / (2 * T) := by
      rw [shellEnergy, hρ2, ← a2, sqrt_sq a0]
    have eb : shellEnergy m₂ (ρ T) = (T ^ 2 + m₂ ^ 2 - m₁ ^ 2) / (2 * T) := by
      rw [shellEnergy, hρ2, ← hsymm, ← b2, sqrt_sq b0]
    simp only [hS]
    rw [ea, eb]
    field_simp
    ring
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt S
      (r / shellEnergy m₁ r + r / shellEnergy m₂ r) (Ioi 0) r := fun r hr =>
    ((hasDerivAt_shellEnergy m₁ hr).add (hasDerivAt_shellEnergy m₂ hr)).hasDerivWithinAt
  have hinj : InjOn S (Ioi 0) := fun x hx y hy h => by
    rw [← (hinv x hx).2, ← (hinv y hy).2, h]
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := hr
  have a0 := shellEnergy_pos m₁ hr0
  have b0 := shellEnergy_pos m₂ hr0
  have hT := hS0 r hr0
  have hk : √(twoShellKallen m₁ m₂ (S r ^ 2)) = 2 * r * S r := by
    have h := (hinv r hr0).2
    simp only [hρ] at h
    rw [div_eq_iff (by positivity)] at h
    rw [h]
    ring
  change _ = ENNReal.ofReal |r / shellEnergy m₁ r + r / shellEnergy m₂ r|
    * (ENNReal.ofReal (√(twoShellKallen m₁ m₂ (S r ^ 2)) / (8 * S r ^ 2)) * G (S r))
  rw [hk, abs_of_pos (add_pos (div_pos hr0 a0) (div_pos hr0 b0)), ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg r), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  simp only [hS]
  field_simp
  ring

/-! ### In motion -/

/-- The energies of the first particle that are possible at the total momentum `a` and the total
energy `T`. -/
private theorem mem_window_iff {m₁ m₂ a T e : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (ha : 0 < a) :
    (m₁ < e ∧ T - e ∈ Ioo (shellEnergy m₂ (a - shellRadius m₁ e))
        (shellEnergy m₂ (a + shellRadius m₁ e)))
      ↔ (0 < T ∧ a ^ 2 + (m₁ + m₂) ^ 2 < T ^ 2)
        ∧ |2 * (T ^ 2 - a ^ 2) * e - T * (T ^ 2 - a ^ 2 + m₁ ^ 2 - m₂ ^ 2)|
          < a * √(twoShellKallen m₁ m₂ (T ^ 2 - a ^ 2)) := by
  set s := T ^ 2 - a ^ 2 with hs
  set δ := s + m₁ ^ 2 - m₂ ^ 2 with hδ
  set lam := twoShellKallen m₁ m₂ s with hlam
  have hlam' : lam = δ ^ 2 - 4 * s * m₁ ^ 2 := rfl
  -- the identity behind both directions
  have key : (2 * s * e - T * δ) ^ 2 - a ^ 2 * lam
      = s * (((T - e) ^ 2 - m₂ ^ 2 - a ^ 2 - (e ^ 2 - m₁ ^ 2)) ^ 2
        - 4 * a ^ 2 * (e ^ 2 - m₁ ^ 2)) := by
    rw [hlam', hδ, hs]
    ring
  have window : ∀ r, 0 < r → r ^ 2 = e ^ 2 - m₁ ^ 2 →
      (T - e ∈ Ioo (shellEnergy m₂ (a - r)) (shellEnergy m₂ (a + r))
        ↔ 0 < T - e
          ∧ |(T - e) ^ 2 - m₂ ^ 2 - a ^ 2 - (e ^ 2 - m₁ ^ 2)| < 2 * a * r) := by
    intro r hr hr2
    have lo : (a - r) ^ 2 + m₂ ^ 2 = a ^ 2 + (e ^ 2 - m₁ ^ 2) + m₂ ^ 2 - 2 * a * r := by
      rw [← hr2]; ring
    have hi : (a + r) ^ 2 + m₂ ^ 2 = a ^ 2 + (e ^ 2 - m₁ ^ 2) + m₂ ^ 2 + 2 * a * r := by
      rw [← hr2]; ring
    rw [mem_Ioo, abs_lt]
    constructor
    · rintro ⟨l, u⟩
      have h0 : 0 < T - e := (shellEnergy_nonneg _ _).trans_lt l
      have l' := pow_lt_pow_left₀ l (shellEnergy_nonneg _ _) two_ne_zero
      have u' := pow_lt_pow_left₀ u h0.le two_ne_zero
      rw [shellEnergy_sq, lo] at l'
      rw [shellEnergy_sq, hi] at u'
      exact ⟨h0, by linarith, by linarith⟩
    · rintro ⟨h0, l, u⟩
      constructor
      · refine (pow_lt_pow_iff_left₀ (shellEnergy_nonneg _ _) h0.le two_ne_zero).1 ?_
        rw [shellEnergy_sq, lo]
        linarith
      · refine (pow_lt_pow_iff_left₀ h0.le (shellEnergy_nonneg _ _) two_ne_zero).1 ?_
        rw [shellEnergy_sq, hi]
        linarith
  constructor
  · rintro ⟨he, hmem⟩
    have he0 : 0 < e := h₁.trans_lt he
    have hr2 : shellRadius m₁ e ^ 2 = e ^ 2 - m₁ ^ 2 :=
      sq_sqrt (sub_nonneg.2 (pow_le_pow_left₀ h₁ he.le 2))
    have hr : 0 < shellRadius m₁ e :=
      sqrt_pos.2 (sub_pos.2 (pow_lt_pow_left₀ he h₁ two_ne_zero))
    set r := shellRadius m₁ e
    obtain ⟨h0, habs⟩ := (window r hr hr2).1 hmem
    have hT : 0 < T := by linarith
    set b := T - e with hb
    -- the second particle
    have hbm : (a - r) ^ 2 + m₂ ^ 2 < b ^ 2 := by
      have := (abs_lt.1 habs).1
      nlinarith
    set q := √(b ^ 2 - m₂ ^ 2) with hq
    have hq2 : q ^ 2 = b ^ 2 - m₂ ^ 2 := sq_sqrt (by nlinarith [sq_nonneg (a - r)])
    have hq0 : 0 ≤ q := sqrt_nonneg _
    have haq : a < r + q := by
      have : |a - r| < q := by
        refine abs_lt_of_sq_lt_sq ?_ hq0
        rw [hq2]
        linarith
      linarith [(abs_lt.1 this).2]
    have hcs : r * q + m₁ * m₂ ≤ e * b := by
      refine (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg he0.le h0.le) two_ne_zero).1 ?_
      have e1 : e ^ 2 = r ^ 2 + m₁ ^ 2 := by rw [hr2]; ring
      have e2 : b ^ 2 = q ^ 2 + m₂ ^ 2 := by rw [hq2]; ring
      rw [mul_pow e, e1, e2]
      nlinarith [sq_nonneg (r * m₂ - q * m₁)]
    have hsm : (m₁ + m₂) ^ 2 < s := by
      have h1 : a ^ 2 < (r + q) ^ 2 := pow_lt_pow_left₀ haq ha.le two_ne_zero
      have eT : T = e + b := by rw [hb]; ring
      rw [hs, eT]
      nlinarith
    have hs0 : 0 < s := (sq_nonneg _).trans_lt hsm
    refine ⟨⟨hT, by rw [hs] at hsm; linarith⟩, ?_⟩
    have hlam0 := twoShellKallen_pos h₁ h₂ hsm
    refine abs_lt_of_sq_lt_sq ?_ (mul_nonneg ha.le (sqrt_nonneg _))
    rw [mul_pow, sq_sqrt hlam0.le, ← hlam, ← sub_neg, key]
    refine mul_neg_of_pos_of_neg hs0 (sub_neg.2 ?_)
    have h2 := sq_lt_sq' (abs_lt.1 habs).1 (abs_lt.1 habs).2
    rw [hb] at h2
    rwa [mul_pow, mul_pow, hr2, show (2 : ℝ) ^ 2 = 4 by norm_num] at h2
  · rintro ⟨⟨hT, hsm⟩, habs⟩
    have hsm' : (m₁ + m₂) ^ 2 < s := by rw [hs]; linarith
    have hs0 : 0 < s := (sq_nonneg _).trans_lt hsm'
    have haT : a < T := (pow_lt_pow_iff_left₀ ha.le hT.le two_ne_zero).1 (by
      rw [hs] at hs0; linarith)
    have hlam0 := twoShellKallen_pos h₁ h₂ hsm'
    have hδ' : √lam ≤ δ := by
      have hm : m₂ ^ 2 ≤ s + m₁ ^ 2 := by nlinarith [mul_nonneg h₁ h₂, sq_nonneg m₁]
      refine (sqrt_le_left (by rw [hδ]; linarith)).2 ?_
      nlinarith [mul_nonneg hs0.le (sq_nonneg m₁)]
    have hε : √lam ≤ 2 * s - δ := by
      have hm : m₁ ^ 2 ≤ s + m₂ ^ 2 := by nlinarith [mul_nonneg h₁ h₂, sq_nonneg m₂]
      refine (sqrt_le_left (by rw [hδ]; linarith)).2 ?_
      have : (2 * s - δ) ^ 2 = lam + 4 * s * m₂ ^ 2 := by rw [hlam', hδ]; ring
      rw [this]
      exact le_add_of_nonneg_right (by positivity)
    have h1 := (abs_lt.1 habs).1
    have h2 := (abs_lt.1 habs).2
    have hsq := sq_lt_sq' h1 h2
    rw [mul_pow, sq_sqrt hlam0.le, ← hlam, ← sub_neg, key] at hsq
    have hsq' := sub_neg.1 (neg_of_mul_neg_right hsq hs0.le)
    have he0 : 0 < e := by
      have h3 : a * √lam < T * δ :=
        (mul_le_mul_of_nonneg_left hδ' ha.le).trans_lt
          (mul_lt_mul_of_pos_right haT ((sqrt_pos.2 hlam0).trans_le hδ'))
      have : 0 < 2 * s * e := by linarith
      exact (mul_pos_iff_of_pos_left (by positivity)).1 this
    have h0 : 0 < T - e := by
      have h3 : a * √lam < T * (2 * s - δ) :=
        (mul_le_mul_of_nonneg_left hε ha.le).trans_lt
          (mul_lt_mul_of_pos_right haT ((sqrt_pos.2 hlam0).trans_le hε))
      have : 0 < 2 * s * (T - e) := by nlinarith
      exact (mul_pos_iff_of_pos_left (by positivity)).1 this
    have hem : 0 < e ^ 2 - m₁ ^ 2 := by
      have : 0 < 4 * a ^ 2 * (e ^ 2 - m₁ ^ 2) := (sq_nonneg _).trans_lt hsq'
      exact (mul_pos_iff_of_pos_left (by positivity)).1 this
    have he : m₁ < e := (pow_lt_pow_iff_left₀ h₁ he0.le two_ne_zero).1 (sub_pos.1 hem)
    refine ⟨he, ?_⟩
    have hr2 : shellRadius m₁ e ^ 2 = e ^ 2 - m₁ ^ 2 := sq_sqrt hem.le
    have hr : 0 < shellRadius m₁ e := sqrt_pos.2 hem
    refine (window _ hr hr2).2 ⟨h0, abs_lt_of_sq_lt_sq ?_ (by positivity)⟩
    rw [mul_pow, mul_pow, hr2]
    linarith

private theorem two_shells_moving {m₁ m₂ a : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (ha : 0 < a)
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ e in Ioi m₁, ∫⁻ e' in Ioo (shellEnergy m₂ (a - shellRadius m₁ e))
        (shellEnergy m₂ (a + shellRadius m₁ e)), G (e + e')
      = ∫⁻ T in Ioi (√(a ^ 2 + (m₁ + m₂) ^ 2)),
          ENNReal.ofReal (a * √(twoShellKallen m₁ m₂ (T ^ 2 - a ^ 2)) / (T ^ 2 - a ^ 2))
            * G T := by
  set I : ℝ → Set ℝ := fun e => Ioo (shellEnergy m₂ (a - shellRadius m₁ e))
    (shellEnergy m₂ (a + shellRadius m₁ e)) with hI
  set W : Set (ℝ × ℝ) := {x | m₁ < x.1 ∧ x.2 - x.1 ∈ I x.1} with hW
  have hWm : MeasurableSet W := by
    have A : Measurable fun x : ℝ × ℝ => shellEnergy m₂ (a - shellRadius m₁ x.1) := by fun_prop
    have B : Measurable fun x : ℝ × ℝ => shellEnergy m₂ (a + shellRadius m₁ x.1) := by fun_prop
    have C : Measurable fun x : ℝ × ℝ => x.2 - x.1 := by fun_prop
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt A C).inter (measurableSet_lt C B))
  set F : ℝ → ℝ → ℝ≥0∞ := fun e T => W.indicator (fun x => G x.2) (e, T) with hF
  have hFm : Measurable (Function.uncurry F) := (hG.comp measurable_snd).indicator hWm
  -- the sum of the energies as the variable
  have h1 : ∫⁻ e in Ioi m₁, ∫⁻ e' in I e, G (e + e') = ∫⁻ e, ∫⁻ T, F e T := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun e => ?_
    by_cases he : m₁ < e
    swap
    · rw [indicator_of_notMem (show e ∉ Ioi m₁ from he)]
      have : F e = 0 := by
        funext T
        exact indicator_of_notMem (fun h : (e, T) ∈ W => he h.1) _
      rw [this]
      exact lintegral_zero.symm
    rw [indicator_of_mem (show e ∈ Ioi m₁ from he), ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_sub_right_eq_self (fun e' => (I e).indicator (fun e' => G (e + e')) e') e]
    refine lintegral_congr fun T => ?_
    simp only [hF, indicator_apply, hW, mem_ofPred_eq, he, true_and, add_sub_cancel]
  rw [h1, lintegral_lintegral_swap hFm.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun T => ?_
  have hmem : ∀ e, (e, T) ∈ W ↔ (0 < T ∧ a ^ 2 + (m₁ + m₂) ^ 2 < T ^ 2)
      ∧ |2 * (T ^ 2 - a ^ 2) * e - T * (T ^ 2 - a ^ 2 + m₁ ^ 2 - m₂ ^ 2)|
        < a * √(twoShellKallen m₁ m₂ (T ^ 2 - a ^ 2)) := fun e => mem_window_iff h₁ h₂ ha
  have hT0 : T ∈ Ioi (√(a ^ 2 + (m₁ + m₂) ^ 2))
      ↔ 0 < T ∧ a ^ 2 + (m₁ + m₂) ^ 2 < T ^ 2 := by
    refine ⟨fun h => ?_, fun h => (sqrt_lt' h.1).2 h.2⟩
    have h0 : 0 < T := (sqrt_nonneg _).trans_lt h
    exact ⟨h0, (sqrt_lt' h0).1 h⟩
  by_cases hT : 0 < T ∧ a ^ 2 + (m₁ + m₂) ^ 2 < T ^ 2
  swap
  · rw [indicator_of_notMem (mt hT0.1 hT)]
    have : (fun e => F e T) = 0 := by
      funext e
      exact indicator_of_notMem (fun h : (e, T) ∈ W => hT ((hmem e).1 h).1) _
    rw [this]
    exact lintegral_zero
  rw [indicator_of_mem (hT0.2 hT)]
  set s := T ^ 2 - a ^ 2 with hs
  have hs0 : 0 < s := by
    rw [hs]
    nlinarith [hT.2, sq_nonneg (m₁ + m₂)]
  set c := T * (s + m₁ ^ 2 - m₂ ^ 2) / (2 * s) with hc
  set h := a * √(twoShellKallen m₁ m₂ s) / (2 * s) with hh
  have hF' : (fun e => F e T) = (Ioo (c - h) (c + h)).indicator fun _ => G T := by
    funext e
    have e1 : 2 * s * e - T * (s + m₁ ^ 2 - m₂ ^ 2) = 2 * s * (e - c) := by
      rw [hc]
      field_simp
    have e2 : a * √(twoShellKallen m₁ m₂ s) = 2 * s * h := by
      rw [hh]
      field_simp
    have : (e, T) ∈ W ↔ e ∈ Ioo (c - h) (c + h) := by
      rw [hmem, and_iff_right hT, e1, e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * s),
        mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 * s), abs_sub_lt_iff, mem_Ioo]
      constructor <;> rintro ⟨u, v⟩ <;> constructor <;> linarith
    simp only [hF, indicator_apply, this]
  rw [hF', lintegral_indicator_const measurableSet_Ioo, volume_Ioo, mul_comm]
  congr 2
  rw [hh]
  field_simp
  ring

/-- **The phase space of two particles with the total momentum `P`**. -/
theorem lintegral_two_shells {m₁ m₂ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (P : V) {G : ℝ → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ p : V, ENNReal.ofReal (4 * shellEnergy m₁ ‖p‖ * shellEnergy m₂ ‖P - p‖)⁻¹
        * G (shellEnergy m₁ ‖p‖ + shellEnergy m₂ ‖P - p‖)
      = ENNReal.ofReal (π / 2) * ∫⁻ T in Ioi (√(‖P‖ ^ 2 + (m₁ + m₂) ^ 2)),
          ENNReal.ofReal (√(twoShellKallen m₁ m₂ (T ^ 2 - ‖P‖ ^ 2)) / (T ^ 2 - ‖P‖ ^ 2))
            * G T := by
  set a := ‖P‖ with ha
  set g : ℝ → ℝ → ℝ≥0∞ := fun r s => ENNReal.ofReal (4 * shellEnergy m₁ r * shellEnergy m₂ s)⁻¹
    * G (shellEnergy m₁ r + shellEnergy m₂ s) with hg
  have hgm : Measurable (Function.uncurry g) := by
    refine Measurable.mul (by fun_prop) (hG.comp (by fun_prop))
  have h0 : ∫⁻ p : V, g ‖p‖ ‖P - p‖ = ∫⁻ p : V, g ‖p‖ ‖-P + p‖ := by
    refine lintegral_congr fun p => ?_
    rw [neg_add_eq_sub, norm_sub_rev]
  rw [h0, lintegral_norm_norm_add hgm, norm_neg, ← ha]
  have ha0 : 0 ≤ a := norm_nonneg _
  rcases ha0.eq_or_lt with hz | hapos
  · rw [← hz]
    have step : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2)
        * ∫⁻ z in Ioo (-1 : ℝ) 1, g r (thirdSide 0 r z)
        = 2 * (ENNReal.ofReal (r ^ 2) * g r r) := by
      intro r hr
      have e : ∀ z, thirdSide 0 r z = r := fun z => by
        rw [thirdSide, show (0 : ℝ) ^ 2 + r ^ 2 + 2 * 0 * r * z = r ^ 2 by ring,
          sqrt_sq (le_of_lt hr)]
      simp only [e]
      rw [setLIntegral_const, volume_Ioo, show (1 : ℝ) - -1 = 2 by norm_num,
        ENNReal.ofReal_ofNat]
      ring
    have hs : √(0 ^ 2 + (m₁ + m₂) ^ 2) = m₁ + m₂ := by
      rw [zero_pow two_ne_zero, zero_add, sqrt_sq (add_nonneg h₁ h₂)]
    rw [setLIntegral_congr_fun measurableSet_Ioi step,
      lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    simp only [hg]
    rw [two_shells_rest h₁ h₂, hs, ← mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofNat_ne_top)]
    refine lintegral_congr fun T => ?_
    simp only [zero_pow two_ne_zero, sub_zero, ← mul_assoc]
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  · have step : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2)
        * ∫⁻ z in Ioo (-1 : ℝ) 1, g r (thirdSide a r z)
        = ENNReal.ofReal (1 / (4 * a)) * (ENNReal.ofReal (r / shellEnergy m₁ r)
          * ∫⁻ e' in Ioo (shellEnergy m₂ (a - shellRadius m₁ (shellEnergy m₁ r)))
            (shellEnergy m₂ (a + shellRadius m₁ (shellEnergy m₁ r))),
              G (shellEnergy m₁ r + e')) := by
      intro r hr
      have hr0 : 0 < r := hr
      have e1 := shellEnergy_pos m₁ hr0
      set e := shellEnergy m₁ r with he
      rw [shellRadius_shellEnergy m₁ hr0.le]
      simp only [hg, ← he]
      rw [lintegral_thirdSide m₂ hapos hr0 (fun e' => ENNReal.ofReal (4 * e * e')⁻¹ * G (e + e'))]
      have h3 : ∀ e' ∈ Ioo (shellEnergy m₂ (a - r)) (shellEnergy m₂ (a + r)),
          ENNReal.ofReal (e' / (a * r)) * (ENNReal.ofReal (4 * e * e')⁻¹ * G (e + e'))
            = ENNReal.ofReal (1 / (4 * e * (a * r))) * G (e + e') := by
        intro e' he'
        have h0 : 0 < e' := (shellEnergy_nonneg _ _).trans_lt he'.1
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp
      rw [setLIntegral_congr_fun measurableSet_Ioo h3,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), ← mul_assoc (ENNReal.ofReal (1 / (4 * a))),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp
    rw [setLIntegral_congr_fun measurableSet_Ioi step,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_radius_energy h₁ (fun e => ∫⁻ e' in Ioo (shellEnergy m₂ (a - shellRadius m₁ e))
        (shellEnergy m₂ (a + shellRadius m₁ e)), G (e + e')),
      two_shells_moving h₁ h₂ hapos hG, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun T => ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
    ring

end PhysicsMath.Mathematics
