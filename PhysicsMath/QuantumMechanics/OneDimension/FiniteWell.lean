module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import PhysicsMath.QuantumMechanics.OneDimension.BoundStates

/-!
# The square well of finite depth

The potential is `-V₀` on `[-a, a]` and zero outside. A nonzero solution that decays on both sides
exists exactly for the energies `-ħ²κ²/2m` with

`κ = q tan qa` (even states) or `κ = -q cot qa` (odd states), `q² + κ² = 2mV₀/ħ²`, `q > 0`.

With `q = Q cos θ`, `κ = Q sin θ`, `Q = √(2mV₀)/ħ`, both conditions become
`Qa cos θ - θ = nπ/2`, one equation for each `n ≥ 0` with `nπ/2 < Qa`. Hence the number of bound
states is `⌈2a√(2mV₀)/(πħ)⌉`: there is always at least one.

## Physical assumptions
Those of `Scattering.lean`.

## Main definitions
- `finiteWell m V₀ a`

## Main results
- `isBoundEnergy_finiteWell_iff_exists_q`: the conditions on the energy
- `ncard_isBoundEnergy_finiteWell`: **the number of bound states**

## References
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §22
-/

@[expose] public section

open Set Filter Topology Real

namespace PhysicsMath.QuantumMechanics.OneDimension

open Mathematics Scatterer

/-- The square well of depth `V₀` and width `2a`, for a particle of mass `m`. -/
def finiteWell (m : ℝ) (hm : 0 < m) (V₀ a : ℝ) (ha : 0 < a) : Scatterer where
  mass := m
  mass_pos := hm
  left := -a
  right := a
  left_le_right := by linarith
  inner := fun _ => -V₀
  continuous_inner := continuous_const

variable {m V₀ a ħ E : ℝ} (hm : 0 < m) (ha : 0 < a)

/-- The values at the right end of the solution with `ψ(-a) = c`, `ψ'(-a) = κc`. -/
private theorem data_right {ψ φ η ξ : ℝ → ℂ} {c : ℝ}
    (h : (finiteWell m hm V₀ a ha).IsState ħ E ψ φ) (h' : IsSecondOrderSolution (fun _ => c) η ξ)
    (hc : c = 2 * m / ħ ^ 2 * (-V₀ - E)) (h0 : ψ (-a) = η (-a)) (h1 : φ (-a) = ξ (-a)) :
    ψ a = η a ∧ φ a = ξ a := by
  refine IsSecondOrderSolution.eqOn_Icc_of_eq_left h h'
    ((finiteWell m hm V₀ a ha).isRegularCoefficient_coefficient ħ E) (b := -a) (c := a)
    (fun x hx => ?_) h0 h1 a ⟨by linarith, le_rfl⟩
  have m' : x ∈ Icc (finiteWell m hm V₀ a ha).left (finiteWell m hm V₀ a ha).right :=
    Ioo_subset_Icc_self hx
  rw [hc, waveCoefficient, Scatterer.potential, indicator_of_mem m']
  simp only [finiteWell]

/-- A bound state of energy `E < 0` is a nonzero state with the two conditions at the ends. -/
private theorem isBoundEnergy_iff_ends (hħ : 0 < ħ) (hE : E < 0) :
    (finiteWell m hm V₀ a ha).IsBoundEnergy ħ E ↔
      ∃ ψ φ, (finiteWell m hm V₀ a ha).IsState ħ E ψ φ ∧ ψ (-a) = 1
        ∧ φ (-a) = ((finiteWell m hm V₀ a ha).decayConstant ħ E : ℂ)
        ∧ φ a = -((finiteWell m hm V₀ a ha).decayConstant ħ E : ℂ) * ψ a := by
  set S := finiteWell m hm V₀ a ha with hS
  have l : S.left = -a := by simp only [hS, finiteWell]
  have r : S.right = a := by simp only [hS, finiteWell]
  set κ := S.decayConstant ħ E with hκ
  constructor
  · rintro ⟨ψ, φ, h, hne, ht, hb⟩
    have eb := (tendsto_atBot_iff h hħ hE).1 hb
    have et := (tendsto_atTop_iff h hħ hE).1 ht
    rw [l, ← hκ] at eb
    rw [r, ← hκ] at et
    have c0 : ψ (-a) ≠ 0 := fun c => hne (h.eq_zero c (by rw [eb, c, mul_zero]))
    refine ⟨fun x => (ψ (-a))⁻¹ * ψ x, fun x => (ψ (-a))⁻¹ * φ x,
      IsSecondOrderSolution.map (ContinuousLinearMap.mul ℝ ℂ (ψ (-a))⁻¹) h,
      inv_mul_cancel₀ c0, ?_, ?_⟩
    · simp only [eb]
      field_simp
    · simp only [et]
      ring
  · rintro ⟨ψ, φ, h, h0, h1, h2⟩
    refine ⟨ψ, φ, h, fun c => ?_, (tendsto_atTop_iff h hħ hE).2 (by rw [r]; exact h2),
      (tendsto_atBot_iff h hħ hE).2 (by rw [l, h0, mul_one]; exact h1)⟩
    rw [c] at h0
    exact zero_ne_one h0

/-- For `E < 0` there is a bound state exactly if `E > -V₀` and, with
`q = √(2m(E + V₀))/ħ`, `2κq cos 2qa + (κ² - q²) sin 2qa = 0`. -/
private theorem isBoundEnergy_iff_det (hħ : 0 < ħ) (hE : E < 0) :
    (finiteWell m hm V₀ a ha).IsBoundEnergy ħ E ↔
      0 < E + V₀ ∧
        2 * (finiteWell m hm V₀ a ha).decayConstant ħ E * (√(2 * m * (E + V₀)) / ħ)
            * cos (2 * (√(2 * m * (E + V₀)) / ħ * a))
          + ((finiteWell m hm V₀ a ha).decayConstant ħ E ^ 2 - (√(2 * m * (E + V₀)) / ħ) ^ 2)
            * sin (2 * (√(2 * m * (E + V₀)) / ħ * a)) = 0 := by
  rw [isBoundEnergy_iff_ends hm ha hħ hE]
  set S := finiteWell m hm V₀ a ha with hS
  set κ := S.decayConstant ħ E with hκd
  have hκ : 0 < κ := decayConstant_pos hħ hE
  set q := √(2 * m * (E + V₀)) / ħ with hqd
  have exists_data : ∃ ψ φ, S.IsState ħ E ψ φ ∧ ψ (-a) = 1 ∧ φ (-a) = (κ : ℂ) :=
    S.exists_isState ħ E (-a) 1 κ
  have len : a - -a = 2 * a := by ring
  by_cases hV : 0 < E + V₀
  swap
  · -- at or below the bottom of the well the two conditions contradict each other
    refine iff_of_false ?_ fun h => hV h.1
    rintro ⟨ψ, φ, h, h0, h1, h2⟩
    rw [not_lt] at hV
    rcases hV.lt_or_eq with hV | hV
    · set μ := √(2 * m * -(E + V₀)) / ħ with hμd
      have hμ : 0 < μ := div_pos (sqrt_pos.2 (by nlinarith)) hħ
      obtain ⟨e0, e1⟩ := data_right hm ha h (isSecondOrderSolution_cosh (-a) 1 (κ : ℂ) hμ.ne')
        (by rw [hμd, div_pow, sq_sqrt (by nlinarith)]; ring) (by simp [h0]) (by simp [h1])
      rw [e0, e1, len] at h2
      have C := cosh_pos (μ * (2 * a))
      have Sp : 0 < sinh (μ * (2 * a)) := sinh_pos_iff.2 (by positivity)
      have real : μ * sinh (μ * (2 * a)) + κ * cosh (μ * (2 * a))
          = -κ * (cosh (μ * (2 * a)) + κ * (sinh (μ * (2 * a)) / μ)) := by
        apply Complex.ofReal_injective
        push_cast at h2 ⊢
        linear_combination h2
      have : 0 < μ * sinh (μ * (2 * a)) + κ * cosh (μ * (2 * a)) := by positivity
      have : 0 < κ * (cosh (μ * (2 * a)) + κ * (sinh (μ * (2 * a)) / μ)) := by positivity
      linarith
    · obtain ⟨e0, e1⟩ := data_right hm ha h (isSecondOrderSolution_affine (-a) 1 (κ : ℂ))
        (by rw [show -V₀ - E = 0 by linarith, mul_zero]) (by simp [h0]) (by simp [h1])
      rw [e0, e1, len] at h2
      have real : κ = -κ * (1 + κ * (2 * a)) := by
        apply Complex.ofReal_injective
        push_cast at h2 ⊢
        linear_combination h2
      have : 0 < κ * (1 + κ * (2 * a)) := by positivity
      linarith
  have hq : 0 < q := div_pos (sqrt_pos.2 (by positivity)) hħ
  have hq2 : -q ^ 2 = 2 * m / ħ ^ 2 * (-V₀ - E) := by
    rw [hqd, div_pow, sq_sqrt (by positivity)]
    ring
  have values : ∀ ψ φ, S.IsState ħ E ψ φ → ψ (-a) = 1 → φ (-a) = (κ : ℂ) →
      ψ a = ((cos (2 * (q * a)) + κ * (sin (2 * (q * a)) / q) : ℝ) : ℂ) ∧
        φ a = ((-(q * sin (2 * (q * a))) + κ * cos (2 * (q * a)) : ℝ) : ℂ) := by
    intro ψ φ h h0 h1
    obtain ⟨e0, e1⟩ := data_right hm ha h (isSecondOrderSolution_cos (-a) 1 (κ : ℂ) hq.ne')
      hq2 (by simp [h0]) (by simp [h1])
    have arg : q * (2 * a) = 2 * (q * a) := by ring
    rw [e0, e1, len, arg]
    push_cast
    exact ⟨by ring, by ring⟩
  have algebra : (-(q * sin (2 * (q * a))) + κ * cos (2 * (q * a))
        = -κ * (cos (2 * (q * a)) + κ * (sin (2 * (q * a)) / q))) ↔
      2 * κ * q * cos (2 * (q * a)) + (κ ^ 2 - q ^ 2) * sin (2 * (q * a)) = 0 := by
    have e : 2 * κ * q * cos (2 * (q * a)) + (κ ^ 2 - q ^ 2) * sin (2 * (q * a))
        = q * ((-(q * sin (2 * (q * a))) + κ * cos (2 * (q * a)))
          - -κ * (cos (2 * (q * a)) + κ * (sin (2 * (q * a)) / q))) := by
      field_simp
      ring
    rw [e, mul_eq_zero, or_iff_right hq.ne', sub_eq_zero]
  rw [and_iff_right hV, ← algebra]
  constructor
  · rintro ⟨ψ, φ, h, h0, h1, h2⟩
    obtain ⟨v0, v1⟩ := values ψ φ h h0 h1
    rw [v0, v1] at h2
    apply Complex.ofReal_injective
    rw [h2]
    push_cast
    ring
  · intro e
    obtain ⟨ψ, φ, h, h0, h1⟩ := exists_data
    obtain ⟨v0, v1⟩ := values ψ φ h h0 h1
    refine ⟨ψ, φ, h, h0, h1, ?_⟩
    rw [v0, v1, e]
    push_cast
    ring

/-- **The energies of the bound states**: `-ħ²κ²/2m` with `q² + κ² = 2mV₀/ħ²` and
`κ = q tan qa` or `κ = -q cot qa`. -/
theorem isBoundEnergy_finiteWell_iff_exists_q (hħ : 0 < ħ) (hE : E < 0) :
    (finiteWell m hm V₀ a ha).IsBoundEnergy ħ E ↔
      ∃ q : ℝ, 0 < q ∧ q ^ 2 + (finiteWell m hm V₀ a ha).decayConstant ħ E ^ 2
          = 2 * m * V₀ / ħ ^ 2 ∧
        ((finiteWell m hm V₀ a ha).decayConstant ħ E = q * tan (q * a) ∨
          (finiteWell m hm V₀ a ha).decayConstant ħ E = -(q * cot (q * a))) := by
  rw [isBoundEnergy_iff_det hm ha hħ hE]
  set κ := (finiteWell m hm V₀ a ha).decayConstant ħ E with hκd
  have hκ : 0 < κ := decayConstant_pos hħ hE
  have hκ2 : κ ^ 2 = 2 * m * -E / ħ ^ 2 := by
    have : 0 ≤ 2 * m * -E := by nlinarith
    simp only [hκd, decayConstant, finiteWell]
    rw [div_pow, sq_sqrt this]
  -- the determinant factorizes into the even and the odd condition
  have split : ∀ q : ℝ, 0 < q →
      (2 * κ * q * cos (2 * (q * a)) + (κ ^ 2 - q ^ 2) * sin (2 * (q * a)) = 0 ↔
        κ = q * tan (q * a) ∨ κ = -(q * cot (q * a))) := by
    intro q hq
    have f : 2 * κ * q * cos (2 * (q * a)) + (κ ^ 2 - q ^ 2) * sin (2 * (q * a))
        = 2 * ((κ * cos (q * a) - q * sin (q * a)) * (κ * sin (q * a) + q * cos (q * a))) := by
      rw [cos_two_mul', sin_two_mul]
      ring
    have even : κ * cos (q * a) - q * sin (q * a) = 0 ↔ κ = q * tan (q * a) := by
      rw [tan_eq_sin_div_cos]
      by_cases hc : cos (q * a) = 0
      · have hs : sin (q * a) ≠ 0 := fun hs => by
          simpa [hs, hc] using sin_sq_add_cos_sq (q * a)
        simp [hc, hs, hq.ne', hκ.ne']
      · rw [sub_eq_zero, ← mul_div_assoc, eq_div_iff hc]
    have odd : κ * sin (q * a) + q * cos (q * a) = 0 ↔ κ = -(q * cot (q * a)) := by
      rw [cot_eq_cos_div_sin]
      by_cases hs : sin (q * a) = 0
      · have hc : cos (q * a) ≠ 0 := fun hc => by
          simpa [hs, hc] using sin_sq_add_cos_sq (q * a)
        simp [hc, hs, hq.ne', hκ.ne']
      · rw [add_eq_zero_iff_eq_neg, ← mul_div_assoc, ← neg_div, eq_div_iff hs]
    rw [f, mul_eq_zero, or_iff_right two_ne_zero, mul_eq_zero, even, odd]
  constructor
  · rintro ⟨hV, h⟩
    have hq : 0 < √(2 * m * (E + V₀)) / ħ := div_pos (sqrt_pos.2 (by positivity)) hħ
    refine ⟨_, hq, ?_, (split _ hq).1 h⟩
    rw [div_pow, sq_sqrt (by positivity), hκ2]
    ring
  · rintro ⟨q, hq, hsum, h⟩
    have hq2 : q ^ 2 = 2 * m * (E + V₀) / ħ ^ 2 := by
      rw [eq_sub_of_add_eq hsum, hκ2]
      ring
    have hV : 0 < E + V₀ := by
      have h1 : 0 < 2 * m * (E + V₀) := by
        have := mul_pos (pow_pos hq 2) (pow_pos hħ 2)
        rwa [hq2, div_mul_cancel₀ _ (pow_ne_zero 2 hħ.ne')] at this
      exact pos_of_mul_pos_right h1 (by positivity)
    have e : √(2 * m * (E + V₀)) / ħ = q := by
      rw [← sqrt_sq hq.le, hq2, sqrt_div' _ (sq_nonneg _), sqrt_sq hħ.le]
    rw [e]
    exact ⟨hV, (split q hq).2 h⟩

/-- In terms of the angle `θ` with `E = -V₀ sin² θ`. -/
private theorem isBoundEnergy_angle (hV : 0 < V₀) (hħ : 0 < ħ) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < π / 2) :
    (finiteWell m hm V₀ a ha).IsBoundEnergy ħ (-(V₀ * sin θ ^ 2)) ↔
      ∃ n : ℕ, √(2 * m * V₀) / ħ * a * cos θ - θ = n * (π / 2) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have hE : -(V₀ * sin θ ^ 2) < 0 := neg_neg_of_pos (by positivity)
  set Q := √(2 * m * V₀) / ħ with hQ
  have hQ0 : 0 < Q := div_pos (sqrt_pos.2 (by positivity)) hħ
  have root : ∀ t : ℝ, 0 ≤ t → √(2 * m * (V₀ * t ^ 2)) / ħ = Q * t := by
    intro t ht
    rw [← mul_assoc, sqrt_mul (by positivity), sqrt_sq ht, hQ, div_mul_eq_mul_div]
  have hκ : (finiteWell m hm V₀ a ha).decayConstant ħ (-(V₀ * sin θ ^ 2)) = Q * sin θ := by
    simp only [decayConstant, finiteWell, neg_neg]
    exact root _ hs.le
  have hsum : -(V₀ * sin θ ^ 2) + V₀ = V₀ * cos θ ^ 2 := by
    rw [cos_sq']
    ring
  rw [isBoundEnergy_iff_det hm ha hħ hE, hκ, hsum, root _ hc.le,
    and_iff_right (by positivity : 0 < V₀ * cos θ ^ 2)]
  set z := Q * a * cos θ with hz
  have arg : Q * cos θ * a = z := by rw [hz]; ring
  have det : 2 * (Q * sin θ) * (Q * cos θ) * cos (2 * z)
      + ((Q * sin θ) ^ 2 - (Q * cos θ) ^ 2) * sin (2 * z)
      = -(Q ^ 2 * sin (2 * (z - θ))) := by
    rw [mul_sub, sin_sub, sin_two_mul θ, cos_two_mul' θ]
    ring
  rw [arg, det, neg_eq_zero, mul_eq_zero, or_iff_right (pow_ne_zero 2 hQ0.ne'),
    sin_eq_zero_iff]
  have hz0 : 0 ≤ z := by positivity
  constructor
  · rintro ⟨k, hk⟩
    have hk' : (k : ℝ) * (π / 2) = z - θ := by linarith
    have : (-1 : ℝ) < k := by
      by_contra h
      have := mul_le_mul_of_nonneg_right (not_lt.1 h) (by positivity : (0 : ℝ) ≤ π / 2)
      linarith
    have : -1 < k := by exact_mod_cast this
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
    exact ⟨n, by exact_mod_cast hk'.symm⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hn]
    push_cast
    ring

/-- **The number of bound states** of the square well is `⌈2a√(2mV₀)/(πħ)⌉`, so there is always
at least one, however shallow the well. -/
theorem ncard_isBoundEnergy_finiteWell (hV : 0 < V₀) (hħ : 0 < ħ) :
    {E | (finiteWell m hm V₀ a ha).IsBoundEnergy ħ E}.ncard
      = ⌈2 * a * √(2 * m * V₀) / (π * ħ)⌉₊ := by
  set S := finiteWell m hm V₀ a ha with hS
  set z₀ := √(2 * m * V₀) / ħ * a with hz₀
  have hz0 : 0 < z₀ := mul_pos (div_pos (sqrt_pos.2 (by positivity)) hħ) ha
  set N := ⌈2 * a * √(2 * m * V₀) / (π * ħ)⌉₊ with hN
  have hNz : 2 * a * √(2 * m * V₀) / (π * ħ) = z₀ / (π / 2) := by
    rw [hz₀]
    field_simp
  have lt_N : ∀ n : ℕ, n < N ↔ n * (π / 2) < z₀ := fun n => by
    rw [hN, Nat.lt_ceil, hNz, lt_div_iff₀ (by positivity)]
  set g : ℝ → ℝ := fun θ => z₀ * cos θ - θ with hg
  have anti : StrictAntiOn g (Icc 0 (π / 2)) := by
    intro x hx y hy hxy
    have := strictAntiOn_cos ⟨hx.1, by linarith [hx.2, pi_pos]⟩
      ⟨hy.1, by linarith [hy.2, pi_pos]⟩ hxy
    have := mul_lt_mul_of_pos_left this hz0
    simp only [hg]
    linarith
  have solve : ∀ n : Fin N, ∃ θ ∈ Ioo 0 (π / 2), g θ = (n : ℕ) * (π / 2) := by
    intro n
    have hgc : Continuous g := (continuous_const.mul continuous_cos).sub continuous_id
    have ends : ((n : ℕ) : ℝ) * (π / 2) ∈ Ioo (g (π / 2)) (g 0) := by
      have e0 : g 0 = z₀ := by simp [hg]
      have e1 : g (π / 2) = -(π / 2) := by simp [hg]
      rw [e0, e1]
      refine ⟨lt_of_lt_of_le (neg_neg_of_pos (by positivity)) (by positivity), (lt_N n).1 n.2⟩
    exact intermediate_value_Ioo' (by positivity) hgc.continuousOn ends
  choose θ hθ hgθ using solve
  have energies : {E | S.IsBoundEnergy ħ E} = range fun n => -(V₀ * sin (θ n) ^ 2) := by
    ext E
    constructor
    · intro hb
      obtain ⟨ψ, φ, h, hne, ht, hbt⟩ := hb
      have hE : E < 0 := energy_neg_of_tendsto h hħ hne ht
      have hbound : S.IsBoundEnergy ħ E := ⟨ψ, φ, h, hne, ht, hbt⟩
      have hEV : 0 < E + V₀ := ((isBoundEnergy_iff_det hm ha hħ hE).1 hbound).1
      -- write `E = -V₀ sin² θ`
      set s := √(-E / V₀) with hsd
      have hs0 : 0 < s := sqrt_pos.2 (div_pos (neg_pos.2 hE) hV)
      have hs1 : s < 1 := by
        have : -E / V₀ < 1 := (div_lt_one hV).2 (by linarith)
        have := sqrt_lt_sqrt (div_nonneg (neg_nonneg.2 hE.le) hV.le) this
        rwa [sqrt_one] at this
      set t := arcsin s with htd
      have ht0 : 0 < t := arcsin_pos.2 hs0
      have ht1 : t < π / 2 := arcsin_lt_pi_div_two.2 hs1
      have eE : E = -(V₀ * sin t ^ 2) := by
        rw [htd, sin_arcsin (by linarith) hs1.le, hsd,
          sq_sqrt (div_nonneg (neg_nonneg.2 hE.le) hV.le)]
        field_simp
      rw [eE] at hbound
      obtain ⟨n, hn⟩ := (isBoundEnergy_angle hm ha hV hħ ht0 ht1).1 hbound
      have hn' : g t = n * (π / 2) := hn
      have hnN : n < N := by
        rw [lt_N, ← hn']
        have := anti ⟨le_rfl, by positivity⟩ ⟨ht0.le, ht1.le⟩ ht0
        simpa [hg] using this
      refine ⟨⟨n, hnN⟩, ?_⟩
      have : θ ⟨n, hnN⟩ = t := anti.injOn (Ioo_subset_Icc_self (hθ _)) ⟨ht0.le, ht1.le⟩
        ((hgθ _).trans hn'.symm)
      simp only [this, ← eE]
    · rintro ⟨n, rfl⟩
      exact (isBoundEnergy_angle hm ha hV hħ (hθ n).1 (hθ n).2).2 ⟨n, hgθ n⟩
  have inj : Function.Injective fun n => -(V₀ * sin (θ n) ^ 2) := by
    intro i j hij
    have h1 := mul_left_cancel₀ hV.ne' (neg_injective hij)
    have pos : ∀ n, 0 ≤ sin (θ n) := fun n => (sin_pos_of_pos_of_lt_pi (hθ n).1
      (by linarith [(hθ n).2, pi_pos])).le
    have h2 := (pow_left_inj₀ (pos i) (pos j) two_ne_zero).1 h1
    have mem : ∀ n, θ n ∈ Icc (-(π / 2)) (π / 2) := fun n =>
      ⟨by linarith [(hθ n).1, pi_pos], (hθ n).2.le⟩
    have h3 := injOn_sin (mem i) (mem j) h2
    have h4 : ((i : ℕ) : ℝ) * (π / 2) = (j : ℕ) * (π / 2) := by rw [← hgθ i, ← hgθ j, h3]
    have h5 := mul_right_cancel₀ (by positivity : (π / 2) ≠ 0) h4
    exact Fin.ext (by exact_mod_cast h5)
  rw [energies, ← image_univ, ncard_image_of_injective _ inj, ncard_univ, Nat.card_fin]

end PhysicsMath.QuantumMechanics.OneDimension
