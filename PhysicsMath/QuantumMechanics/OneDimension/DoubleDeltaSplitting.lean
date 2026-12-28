module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import PhysicsMath.QuantumMechanics.OneDimension.DoubleDelta

/-!
# The two states of two attracting points

The solutions of `κ = g(1 ± e^{-κd})` for the potential `-λδ(x) - λδ(x - d)`, `g = mλ/ħ²`,
their energies for large distances, and the motion of a superposition of the two states.

## Physical assumptions
- Those of `DoubleDelta.lean`; a superposition of stationary states evolves with the phases
  `e^{-iEt/ħ}`.

## Main results
- `existsUnique_even_level`, `exists_odd_level_iff`: one even state always, **one odd state
  exactly if `gd > 1`**
- `tendsto_splitting`: **the splitting of the two energies is asymptotically
  `(2ħ²g²/m) e^{-gd}`**
- `density_superposition`, `density_mirror`: a particle in a superposition of both states goes
  back and forth between the two points with the frequency `(E_odd - E_even)/ħ`

## Not covered
Completeness of the states, and hence the time evolution of a general initial state.

## References
- S. Albeverio, F. Gesztesy, R. Høegh-Krohn, H. Holden, *Solvable Models in Quantum Mechanics*,
  Springer (1988)
-/

@[expose] public section

open Set Filter Topology Complex

namespace PhysicsMath.QuantumMechanics.OneDimension

/-! ### The two roots -/

/-- **There is exactly one even state**, `κ = g(1 + e^{-κd})`. -/
theorem existsUnique_even_level {g d : ℝ} (hg : 0 < g) (hd : 0 < d) :
    ∃! κ, 0 < κ ∧ κ = g * (1 + Real.exp (-(κ * d))) := by
  set f : ℝ → ℝ := fun κ => κ - g * (1 + Real.exp (-(κ * d))) with hf
  have mono : StrictMono f := fun a b hab => by
    have : Real.exp (-(b * d)) ≤ Real.exp (-(a * d)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hab.le hd.le))
    have := mul_le_mul_of_nonneg_left this hg.le
    simp only [hf]
    linarith
  have c : Continuous f := by
    simp only [hf]
    fun_prop
  have f1 : f g < 0 := by
    have : 0 < g * Real.exp (-(g * d)) := mul_pos hg (Real.exp_pos _)
    simp only [hf]
    linarith
  have f2 : 0 < f (2 * g) := by
    have : Real.exp (-(2 * g * d)) < 1 :=
      Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos (mul_pos two_pos hg) hd))
    have := mul_lt_mul_of_pos_left this hg
    simp only [hf]
    linarith
  obtain ⟨κ, hκ, z⟩ := intermediate_value_Ioo (by linarith : g ≤ 2 * g) c.continuousOn ⟨f1, f2⟩
  refine ⟨κ, ⟨hg.trans hκ.1, sub_eq_zero.1 z⟩, fun a ⟨_, ha⟩ => mono.injective ?_⟩
  rw [z]
  exact sub_eq_zero.2 ha

/-- There is at most one odd state. -/
private theorem odd_level_unique {g d a b : ℝ} (hg : 0 < g) (hd : 0 < d) (ha : 0 < a)
    (hb : 0 < b) (ea : a = g * (1 - Real.exp (-(a * d))))
    (eb : b = g * (1 - Real.exp (-(b * d)))) : a = b := by
  have key : ∀ a b : ℝ, 0 < a → a < b → a = g * (1 - Real.exp (-(a * d))) →
      b = g * (1 - Real.exp (-(b * d))) → False := by
    intro a b ha hab ea eb
    have hb := ha.trans hab
    set t := a / b with ht
    have t0 : 0 < t := div_pos ha hb
    have t1 : t < 1 := (div_lt_one hb).2 hab
    have conv := strictConvexOn_exp.2 (mem_univ (-(b * d))) (mem_univ (0 : ℝ))
      (neg_neg_of_pos (mul_pos hb hd)).ne t0 (sub_pos.2 t1) (add_sub_cancel t 1)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at conv
    have e : t * -(b * d) = -(a * d) := by
      rw [ht]
      field_simp
    rw [e] at conv
    have h1 := mul_lt_mul_of_pos_left conv hg
    have h2 : t * b = a := div_mul_cancel₀ a hb.ne'
    have h3 : t * (g * (1 - Real.exp (-(b * d)))) = a := by rw [← eb, h2]
    linarith
  rcases lt_trichotomy a b with h | h | h
  · exact (key a b ha h ea eb).elim
  · exact h
  · exact (key b a hb h eb ea).elim

/-- **There is an odd state exactly if `gd > 1`**, and then only one. -/
theorem exists_odd_level_iff {g d : ℝ} (hg : 0 < g) (hd : 0 < d) :
    (∃! κ, 0 < κ ∧ κ = g * (1 - Real.exp (-(κ * d)))) ↔ 1 < g * d := by
  constructor
  · rintro ⟨κ, ⟨hκ, e⟩, -⟩
    by_contra h
    rw [not_lt] at h
    have h1 := Real.add_one_lt_exp (neg_ne_zero.2 (mul_pos hκ hd).ne')
    have h2 : g * (1 - Real.exp (-(κ * d))) < g * (κ * d) :=
      mul_lt_mul_of_pos_left (by linarith) hg
    have h3 := mul_le_mul_of_nonneg_left h hκ.le
    linarith
  · intro h
    set y := (g * d - 1) / 2 with hy
    have y0 : 0 < y := by
      rw [hy]
      linarith
    set f : ℝ → ℝ := fun κ => κ - g * (1 - Real.exp (-(κ * d))) with hf
    have c : Continuous f := by
      simp only [hf]
      fun_prop
    have low : f (y / d) < 0 := by
      have e : y / d * d = y := div_mul_cancel₀ y hd.ne'
      have h1 : Real.exp (-y) ≤ 1 / (1 + y) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp y])
      have h2 : y / d < g * (1 - 1 / (1 + y)) := by
        have e' : g * (1 - 1 / (1 + y)) = g * y / (1 + y) := by
          have : (1 + y) ≠ 0 := by linarith
          field_simp
          ring
        rw [e', div_lt_div_iff₀ hd (by linarith)]
        have : 1 + y < g * d := by
          rw [hy]
          linarith
        have := mul_lt_mul_of_pos_left this y0
        linarith
      have h3 := mul_le_mul_of_nonneg_left (sub_le_sub_left h1 1) hg.le
      simp only [hf, e]
      linarith
    have high : 0 < f g := by
      have : 0 < g * Real.exp (-(g * d)) := mul_pos hg (Real.exp_pos _)
      simp only [hf]
      linarith
    have le : y / d ≤ g := by
      rw [div_le_iff₀ hd, hy]
      linarith
    obtain ⟨κ, hκ, z⟩ := intermediate_value_Ioo le c.continuousOn ⟨low, high⟩
    have κ0 : 0 < κ := (div_pos y0 hd).trans hκ.1
    refine ⟨κ, ⟨κ0, sub_eq_zero.1 z⟩, fun a ⟨a0, ea⟩ => ?_⟩
    exact odd_level_unique hg hd a0 κ0 ea (sub_eq_zero.1 z)

/-- For `gd ≥ 2` the odd root exceeds `g/2`. -/
private theorem half_lt_odd_level {g d κ : ℝ} (hg : 0 < g) (hd : 0 < d) (h2 : 2 ≤ g * d)
    (hκ : 0 < κ) (e : κ = g * (1 - Real.exp (-(κ * d)))) : g / 2 < κ := by
  set f : ℝ → ℝ := fun κ => κ - g * (1 - Real.exp (-(κ * d))) with hf
  have c : Continuous f := by
    simp only [hf]
    fun_prop
  have low : f (g / 2) < 0 := by
    have h1 : Real.exp (-(g / 2 * d)) < 1 / 2 := by
      have : Real.exp (-(g / 2 * d)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      exact this.trans_lt (lt_trans Real.exp_neg_one_lt_d9 (by norm_num))
    have := mul_lt_mul_of_pos_left h1 hg
    simp only [hf]
    linarith
  have high : 0 < f g := by
    have : 0 < g * Real.exp (-(g * d)) := mul_pos hg (Real.exp_pos _)
    simp only [hf]
    linarith
  obtain ⟨a, ha, z⟩ := intermediate_value_Ioo (half_le_self hg.le) c.continuousOn ⟨low, high⟩
  rw [odd_level_unique hg hd hκ ((half_pos hg).trans ha.1) e (sub_eq_zero.1 z)]
  exact ha.1

/-- **The splitting of the two levels**: for `d → ∞`, the difference of the energies
`-ħ²κ²/2m` of the odd and of the even state is asymptotically `(2ħ²g²/m) e^{-gd}`. -/
theorem tendsto_splitting {g m ħ : ℝ} (hg : 0 < g) (hm : m ≠ 0) (hħ : ħ ≠ 0) {κe κo : ℝ → ℝ}
    (he : ∀ᶠ d in atTop, κe d = g * (1 + Real.exp (-(κe d * d))))
    (ho : ∀ᶠ d in atTop, 0 < κo d ∧ κo d = g * (1 - Real.exp (-(κo d * d)))) :
    Tendsto (fun d => (-(ħ ^ 2 * κo d ^ 2 / (2 * m)) - -(ħ ^ 2 * κe d ^ 2 / (2 * m)))
      / (2 * ħ ^ 2 * g ^ 2 / m * Real.exp (-(g * d)))) atTop (𝓝 1) := by
  have gd : Tendsto (fun d : ℝ => g * d) atTop atTop := tendsto_id.const_mul_atTop hg
  have xexp : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
    simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have x1 : Tendsto (fun d => g * d * Real.exp (-(g * d))) atTop (𝓝 0) := xexp.comp gd
  have x2 : Tendsto (fun d => 2 * (g * d / 2 * Real.exp (-(g * d / 2)))) atTop (𝓝 0) := by
    have := (xexp.comp (gd.atTop_div_const two_pos)).const_mul 2
    rwa [mul_zero] at this
  -- the facts that hold for large `d`
  have large : ∀ᶠ d in atTop, 0 < d ∧ g ≤ κe d ∧ g / 2 ≤ κo d := by
    filter_upwards [he, ho, eventually_gt_atTop 0, gd.eventually_ge_atTop 2] with d e o d0 d2
    refine ⟨d0, ?_, (half_lt_odd_level hg d0 d2 o.1 o.2).le⟩
    have := mul_pos hg (Real.exp_pos (-(κe d * d)))
    linarith
  have de : Tendsto (fun d => κe d * d - g * d) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ x1
    · filter_upwards [large] with d h
      exact sub_nonneg.2 (mul_le_mul_of_nonneg_right h.2.1 h.1.le)
    · filter_upwards [large, he] with d h e
      have : κe d * d - g * d = g * d * Real.exp (-(κe d * d)) := by
        linear_combination d * e
      rw [this]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_right h.2.1 h.1.le))) (mul_nonneg hg.le h.1.le)
  have do' : Tendsto (fun d => κo d * d - g * d) atTop (𝓝 0) := by
    have : Tendsto (fun d => g * d - κo d * d) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ x2
      · filter_upwards [large, ho] with d h o
        have e : g * d - κo d * d = g * d * Real.exp (-(κo d * d)) := by
          linear_combination (-d) * o.2
        rw [e]
        exact mul_nonneg (mul_nonneg hg.le h.1.le) (Real.exp_pos _).le
      · filter_upwards [large, ho] with d h o
        have e : g * d - κo d * d = g * d * Real.exp (-(κo d * d)) := by
          linear_combination (-d) * o.2
        have b : Real.exp (-(κo d * d)) ≤ Real.exp (-(g * d / 2)) := by
          refine Real.exp_le_exp.2 (neg_le_neg ?_)
          have := mul_le_mul_of_nonneg_right h.2.2 h.1.le
          linarith
        rw [e]
        refine (mul_le_mul_of_nonneg_left b (mul_nonneg hg.le h.1.le)).trans_eq ?_
        ring
    have n := this.neg
    simpa only [neg_sub, neg_zero] using n
  -- the decay constants tend to `g`
  have lim : ∀ κ : ℝ → ℝ, Tendsto (fun d => κ d * d - g * d) atTop (𝓝 0) →
      Tendsto κ atTop (𝓝 g) := by
    intro κ h
    have := (h.div_atTop tendsto_id).add_const g
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with d hd
    have : d ≠ 0 := hd.ne'
    simp only [id]
    field_simp
    ring
  have ex : ∀ κ : ℝ → ℝ, Tendsto (fun d => κ d * d - g * d) atTop (𝓝 0) →
      Tendsto (fun d => Real.exp (-(κ d * d - g * d))) atTop (𝓝 1) := by
    intro κ h
    have := h.neg.rexp
    rwa [neg_zero, Real.exp_zero] at this
  have total := (((ex κe de).add (ex κo do')).div_const 2).mul
    (((lim κe de).add (lim κo do')).div_const (2 * g))
  have one : (1 + 1) / 2 * ((g + g) / (2 * g)) = (1 : ℝ) := by
    field_simp
    ring
  rw [one] at total
  refine total.congr' ?_
  filter_upwards [he, ho] with d e o
  have diff : κe d - κo d = g * (Real.exp (-(κe d * d)) + Real.exp (-(κo d * d))) := by
    linear_combination e - o.2
  have split : ∀ a : ℝ, Real.exp (-(a - g * d)) = Real.exp (-a) / Real.exp (-(g * d)) := by
    intro a
    rw [← Real.exp_sub]
    congr 1
    ring
  have num : -(ħ ^ 2 * κo d ^ 2 / (2 * m)) - -(ħ ^ 2 * κe d ^ 2 / (2 * m))
      = ħ ^ 2 / (2 * m) * ((κe d - κo d) * (κe d + κo d)) := by ring
  have E := (Real.exp_pos (-(g * d))).ne'
  have := hg.ne'
  rw [split, split, num, diff]
  field_simp

/-! ### The motion between the two points -/

/-- The density of a superposition of two stationary states with real wave functions `u`, `v` and
energies `E₁`, `E₂`: it oscillates with the frequency `(E₂ - E₁)/ħ`. -/
theorem density_superposition (u v E₁ E₂ ħ t : ℝ) :
    normSq (u * exp (-(I * (E₁ * t / ħ : ℝ))) + v * exp (-(I * (E₂ * t / ħ : ℝ))))
      = u ^ 2 + v ^ 2 + 2 * u * v * Real.cos ((E₂ - E₁) * t / ħ) := by
  have e : ∀ a : ℝ, exp (-(I * a)) = (Real.cos a : ℂ) - (Real.sin a : ℂ) * I := by
    intro a
    rw [show -(I * (a : ℂ)) = (-a : ℂ) * I by ring, exp_mul_I, cos_neg, sin_neg,
      ofReal_cos, ofReal_sin]
    ring
  have c : (E₂ - E₁) * t / ħ = E₂ * t / ħ - E₁ * t / ħ := by ring
  rw [e, e, c, Real.cos_sub, normSq_apply]
  simp only [add_re, add_im, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im]
  linear_combination u ^ 2 * Real.sin_sq_add_cos_sq (E₁ * t / ħ)
    + v ^ 2 * Real.sin_sq_add_cos_sq (E₂ * t / ħ)

/-- **The particle goes back and forth**: after half a period `πħ/(E₂ - E₁)` the density of a
superposition of the even and the odd state is the mirror image of what it was. -/
theorem density_mirror (d κe κo a b : ℝ) {E₁ E₂ ħ : ℝ} (hE : E₁ ≠ E₂) (hħ : ħ ≠ 0)
    (x t : ℝ) :
    let Ψ : ℝ → ℝ → ℂ := fun x t =>
      (a * moleculeMode d κe 1 x : ℝ) * exp (-(I * (E₁ * t / ħ : ℝ)))
        + (b * moleculeMode d κo (-1) x : ℝ) * exp (-(I * (E₂ * t / ħ : ℝ)))
    normSq (Ψ x (t + Real.pi * ħ / (E₂ - E₁))) = normSq (Ψ (d - x) t) := by
  intro Ψ
  have h1 : ∀ x, |d - x| = |x - d| := fun x => abs_sub_comm d x
  have h2 : |d - x - d| = |x| := by rw [sub_sub_cancel_left, abs_neg]
  have even : moleculeMode d κe 1 (d - x) = moleculeMode d κe 1 x := by
    simp only [moleculeMode, h1, h2]
    ring
  have odd : moleculeMode d κo (-1) (d - x) = -moleculeMode d κo (-1) x := by
    simp only [moleculeMode, h1, h2]
    ring
  have : E₂ - E₁ ≠ 0 := sub_ne_zero.2 hE.symm
  have shift : (E₂ - E₁) * (t + Real.pi * ħ / (E₂ - E₁)) / ħ
      = (E₂ - E₁) * t / ħ + Real.pi := by
    field_simp
  simp only [Ψ, density_superposition, even, odd, shift, Real.cos_add_pi]
  ring

end PhysicsMath.QuantumMechanics.OneDimension
