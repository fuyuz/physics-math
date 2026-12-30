module

public import PhysicsMath.ClassicalMechanics.Chaos.LorenzEquilibria
public import PhysicsMath.Mathematics.CubicUnstableRoot

/-!
# The laser and the equations of Lorenz (Haken)

One mode in resonance with the atoms: the field `E`, the polarization `P` and the inversion `D`
obey `E' = -κ (E - P)`, `P' = -γ⊥ (P - E D)`, `D' = -γ∥ (D - λ + E P)`, with the pump `λ`. With
`x = √b E`, `y = √b P`, `z = λ - D`, the time in units of `1/γ⊥`, `σ = κ/γ⊥`, `b = γ∥/γ⊥` and
`r = λ` these are **exactly the equations of Lorenz**. So for `λ < 1` every solution tends to
`E = 0`, at `λ = 1` the laser starts with `E² = λ - 1`, and this state becomes unstable at a
**second threshold** `λ = σ (σ + b + 3)/(σ - b - 1)`, which exists only for a bad cavity,
`κ > γ⊥ + γ∥`. If the atoms follow the field at once, the field has a saturated gain,
`E' = κ (λ/(1 + E²) - 1) E`.

## Physical assumptions
The equations of Maxwell and Bloch for one mode with real amplitudes, in units in which the
saturation field and the threshold are one (`IsMaxwellBlochSolution`), are an input. `κ`, `γ⊥`,
`γ∥` are positive.

## Main results
- `isMaxwellBlochSolution_iff_isLorenzSolution`: **the laser is a Lorenz system**
- `IsMaxwellBlochSolution.tendsto_dark`, `exists_isMaxwellBlochSolution_leaving_dark`:
  **the threshold**
- `maxwellBloch_steady_iff`: the steady states
- `exists_isMaxwellBlochSolution`, `maxwellBloch_eventually_bounded`
- `maxwellBloch_stable_iff`, `maxwellBloch_unstable`: **the second threshold**
- `IsAdiabaticSolution.hasDerivWithinAt`: saturation

## Not covered
Complex amplitudes and detuning; many modes; the chaos of the solutions above the second
threshold; the derivation of the equations from the atoms and the field.

## References
- H. Haken, *Analogy between higher instabilities in fluids and lasers*, Phys. Lett. A 53, 77
  (1975)
-/

@[expose] public section

open Set Filter Real Matrix PhysicsMath.ClassicalMechanics.Chaos PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.Optics.Lasers

variable {κ γp γl lam : ℝ} {E P D : ℝ → ℝ}

/-- A solution of the equations of Maxwell and Bloch for `t ≥ 0`: the field `E` loses at the rate
`κ` and is driven by the polarization, which decays at the rate `γp = γ⊥`; the inversion `D`
relaxes at the rate `γl = γ∥` to the pump `lam`. -/
structure IsMaxwellBlochSolution (κ γp γl lam : ℝ) (E P D : ℝ → ℝ) : Prop where
  /-- The equation of the field. -/
  field : ∀ t, 0 ≤ t → HasDerivWithinAt E (-κ * (E t - P t)) (Ici 0) t
  /-- The equation of the polarization. -/
  polarization : ∀ t, 0 ≤ t → HasDerivWithinAt P (-γp * (P t - E t * D t)) (Ici 0) t
  /-- The equation of the inversion. -/
  inversion : ∀ t, 0 ≤ t → HasDerivWithinAt D (-γl * (D t - lam + E t * P t)) (Ici 0) t

/-- The variables of Lorenz, `(√b E, √b P, λ - D)` at the time `τ/γ⊥`, with `b = γ∥/γ⊥`. -/
noncomputable def lorenzVariables (γp γl lam : ℝ) (E P D : ℝ → ℝ) (τ : ℝ) : Fin 3 → ℝ :=
  ![√(γl / γp) * E (τ / γp), √(γl / γp) * P (τ / γp), lam - D (τ / γp)]

private theorem hasDerivWithinAt_rescale {f : ℝ → ℝ} {c f' τ : ℝ} (hc : 0 ≤ c)
    (h : HasDerivWithinAt f f' (Ici 0) (τ * c)) :
    HasDerivWithinAt (fun τ => f (τ * c)) (f' * c) (Ici 0) τ :=
  h.comp τ (((hasDerivAt_id τ).mul_const c).congr_deriv (one_mul c)).hasDerivWithinAt
    fun _ ht => mul_nonneg ht hc

/-- **The equations of Maxwell and Bloch are the equations of Lorenz** with `σ = κ/γ⊥`,
`r = λ` and `b = γ∥/γ⊥`. -/
theorem isMaxwellBlochSolution_iff_isLorenzSolution (hp : 0 < γp) (hl : 0 < γl) :
    IsMaxwellBlochSolution κ γp γl lam E P D ↔
      IsLorenzSolution (κ / γp) lam (γl / γp) (lorenzVariables γp γl lam E P D) := by
  set s := √(γl / γp) with hs
  have hs0 : s ≠ 0 := (sqrt_pos.2 (div_pos hl hp)).ne'
  have hs2 : s ^ 2 = γl / γp := sq_sqrt (div_pos hl hp).le
  have hp' := hp.ne'
  have hinv : 0 ≤ γp⁻¹ := inv_nonneg.2 hp.le
  constructor
  · intro h τ hτ
    have ht : 0 ≤ τ * γp⁻¹ := mul_nonneg hτ hinv
    refine hasDerivWithinAt_pi.2 fun i => ?_
    fin_cases i
    · have := (hasDerivWithinAt_rescale hinv (h.field _ ht)).const_mul s
      refine this.congr_deriv ?_
      simp [lorenzField, lorenzVariables, div_eq_mul_inv τ, ← hs]
      ring
    · have := (hasDerivWithinAt_rescale hinv (h.polarization _ ht)).const_mul s
      refine this.congr_deriv ?_
      simp [lorenzField, lorenzVariables, div_eq_mul_inv τ, ← hs]
      field_simp
      ring
    · have := (hasDerivWithinAt_rescale hinv (h.inversion _ ht)).const_sub lam
      refine this.congr_deriv ?_
      simp [lorenzField, lorenzVariables, div_eq_mul_inv τ, ← hs]
      rw [show s * E (τ * γp⁻¹) * (s * P (τ * γp⁻¹))
        = s ^ 2 * (E (τ * γp⁻¹) * P (τ * γp⁻¹)) by ring, hs2]
      field_simp
      ring
  · intro h
    have key : ∀ i : Fin 3, ∀ t, 0 ≤ t → HasDerivWithinAt
        (fun t => lorenzVariables γp γl lam E P D (t * γp) i)
        (lorenzField (κ / γp) lam (γl / γp) (lorenzVariables γp γl lam E P D (t * γp)) i * γp)
        (Ici 0) t := fun i t ht =>
      hasDerivWithinAt_rescale hp.le (hasDerivWithinAt_pi.1 (h _ (mul_nonneg ht hp.le)) i)
    have e : ∀ t, lorenzVariables γp γl lam E P D (t * γp)
        = ![s * E t, s * P t, lam - D t] := fun t => by
      rw [lorenzVariables, mul_div_cancel_right₀ _ hp', ← hs]
    simp only [e] at key
    refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · have := (key 0 t ht).div_const s
      simp only [lorenzField, cons_val_zero, cons_val_one] at this
      refine (this.congr (fun _ _ => (mul_div_cancel_left₀ _ hs0).symm)
        (mul_div_cancel_left₀ _ hs0).symm).congr_deriv ?_
      field_simp
      ring
    · have := (key 1 t ht).div_const s
      simp only [lorenzField, cons_val_zero, cons_val_one, cons_val_two, tail_cons,
        head_cons] at this
      refine (this.congr (fun _ _ => (mul_div_cancel_left₀ _ hs0).symm)
        (mul_div_cancel_left₀ _ hs0).symm).congr_deriv ?_
      field_simp
      ring
    · have := (key 2 t ht).const_sub lam
      simp only [lorenzField, cons_val_zero, cons_val_one, cons_val_two, tail_cons,
        head_cons] at this
      refine (this.congr (fun _ _ => (sub_sub_cancel _ _).symm)
        (sub_sub_cancel _ _).symm).congr_deriv ?_
      rw [show s * E t * (s * P t) = s ^ 2 * (E t * P t) by ring, hs2]
      field_simp
      ring

/-- Every solution of the equations of Lorenz comes from a solution of those of Maxwell and
Bloch. -/
private theorem exists_of_isLorenzSolution (hp : 0 < γp) (hl : 0 < γl) {x : ℝ → Fin 3 → ℝ}
    (hx : IsLorenzSolution (κ / γp) lam (γl / γp) x) :
    ∃ E P D : ℝ → ℝ, IsMaxwellBlochSolution κ γp γl lam E P D
      ∧ lorenzVariables γp γl lam E P D = x := by
  have hs0 : √(γl / γp) ≠ 0 := (sqrt_pos.2 (div_pos hl hp)).ne'
  set E : ℝ → ℝ := fun t => x (t * γp) 0 / √(γl / γp)
  set P : ℝ → ℝ := fun t => x (t * γp) 1 / √(γl / γp)
  set D : ℝ → ℝ := fun t => lam - x (t * γp) 2
  have e : lorenzVariables γp γl lam E P D = x := by
    funext τ i
    have h : τ / γp * γp = τ := div_mul_cancel₀ _ hp.ne'
    fin_cases i <;> simp [lorenzVariables, E, P, D, h, mul_div_cancel₀ _ hs0]
  exact ⟨E, P, D, (isMaxwellBlochSolution_iff_isLorenzSolution hp hl).2 (e ▸ hx), e⟩

/-- **Solutions exist for all times** and every initial value, for a positive pump. -/
theorem exists_isMaxwellBlochSolution (hκ : 0 < κ) (hp : 0 < γp) (hl : 0 < γl) (hlam : 0 < lam)
    (E₀ P₀ D₀ : ℝ) : ∃ E P D : ℝ → ℝ, IsMaxwellBlochSolution κ γp γl lam E P D
      ∧ E 0 = E₀ ∧ P 0 = P₀ ∧ D 0 = D₀ := by
  have hs0 : √(γl / γp) ≠ 0 := (sqrt_pos.2 (div_pos hl hp)).ne'
  obtain ⟨x, h0, hx⟩ := exists_isLorenzSolution (div_pos hκ hp) hlam (div_pos hl hp)
    ![√(γl / γp) * E₀, √(γl / γp) * P₀, lam - D₀]
  obtain ⟨E, P, D, h, e⟩ := exists_of_isLorenzSolution hp hl hx
  have key : ∀ i, lorenzVariables γp γl lam E P D 0 i
      = ![√(γl / γp) * E₀, √(γl / γp) * P₀, lam - D₀] i := fun i => by rw [e, h0]
  refine ⟨E, P, D, h, ?_, ?_, ?_⟩
  · simpa [lorenzVariables, hs0] using key 0
  · simpa [lorenzVariables, hs0] using key 1
  · simpa [lorenzVariables] using key 2

/-- **The solutions enter a bounded region** that does not depend on the initial values. -/
theorem maxwellBloch_eventually_bounded (hκ : 0 < κ) (hp : 0 < γp) (hl : 0 < γl)
    (hlam : 0 < lam) : ∃ R, ∀ E P D, IsMaxwellBlochSolution κ γp γl lam E P D →
      ∀ᶠ t in atTop, |E t| ≤ R ∧ |P t| ≤ R ∧ |D t| ≤ R := by
  have hs : 0 < √(γl / γp) := sqrt_pos.2 (div_pos hl hp)
  obtain ⟨R, hR⟩ := exists_forall_eventually_norm_le (div_pos hκ hp) hlam (div_pos hl hp)
  refine ⟨max (R / √(γl / γp)) (R + |lam|), fun E P D h => ?_⟩
  have hx := hR _ ((isMaxwellBlochSolution_iff_isLorenzSolution hp hl).1 h)
  filter_upwards [(tendsto_id.atTop_mul_const hp).eventually hx] with t ht
  have hb : ∀ i, |lorenzVariables γp γl lam E P D (t * γp) i| ≤ R := fun i =>
    (norm_le_pi_norm _ i).trans ht
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  simp only [lorenzVariables, mul_div_cancel_right₀ _ hp.ne', cons_val_zero, cons_val_one,
    cons_val_two, tail_cons, head_cons, abs_mul, abs_of_pos hs] at h0 h1 h2
  refine ⟨le_max_of_le_left ?_, le_max_of_le_left ?_, le_max_of_le_right ?_⟩
  · rwa [le_div_iff₀' hs]
  · rwa [le_div_iff₀' hs]
  · have := abs_sub_abs_le_abs_sub (D t) lam
    rw [abs_sub_comm] at this
    linarith

/-! ### The threshold -/

/-- **Below threshold the laser stays dark**: for `λ < 1` every solution tends to `E = 0`,
`P = 0`, `D = λ`. -/
theorem IsMaxwellBlochSolution.tendsto_dark (h : IsMaxwellBlochSolution κ γp γl lam E P D)
    (hκ : 0 < κ) (hp : 0 < γp) (hl : 0 < γl) (hlam : lam < 1) :
    Tendsto E atTop (𝓝 0) ∧ Tendsto P atTop (𝓝 0) ∧ Tendsto D atTop (𝓝 lam) := by
  have hs0 : √(γl / γp) ≠ 0 := (sqrt_pos.2 (div_pos hl hp)).ne'
  have hx := tendsto_pi_nhds.1 (tendsto_lorenzSolution_zero (div_pos hκ hp) hlam (div_pos hl hp)
    ((isMaxwellBlochSolution_iff_isLorenzSolution hp hl).1 h))
  have hi : ∀ i, Tendsto (fun t => lorenzVariables γp γl lam E P D (t * γp) i) atTop (𝓝 0) :=
    fun i => (hx i).comp (tendsto_id.atTop_mul_const hp)
  have h0 := (hi 0).div_const √(γl / γp)
  have h1 := (hi 1).div_const √(γl / γp)
  have h2 := (hi 2).const_sub lam
  simp only [lorenzVariables, mul_div_cancel_right₀ _ hp.ne', cons_val_zero, cons_val_one,
    cons_val_two, tail_cons, head_cons, mul_div_cancel_left₀ _ hs0, sub_sub_cancel, zero_div,
    sub_zero] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- **Above threshold the dark state is unstable**: for `λ > 1` there are solutions that start
arbitrarily close to it and leave a fixed neighbourhood of it. -/
theorem exists_isMaxwellBlochSolution_leaving_dark (hκ : 0 < κ) (hp : 0 < γp) (hl : 0 < γl)
    (hlam : 1 < lam) : ∃ δ > 0, ∀ ε > 0, ∃ E₀ P₀ D₀ : ℝ,
      |E₀| < ε ∧ |P₀| < ε ∧ |D₀ - lam| < ε ∧
      ∀ E P D, IsMaxwellBlochSolution κ γp γl lam E P D → E 0 = E₀ → P 0 = P₀ → D 0 = D₀ →
        ∃ t, 0 ≤ t ∧ (δ < |E t| ∨ δ < |P t| ∨ δ < |D t - lam|) := by
  have hs : 0 < √(γl / γp) := sqrt_pos.2 (div_pos hl hp)
  set s := √(γl / γp) with hsdef
  obtain ⟨δ, hδ, h⟩ := exists_forall_norm_gt_of_one_lt (b := γl / γp) (div_pos hκ hp) hlam
  refine ⟨min (δ / s) δ, lt_min (div_pos hδ hs) hδ, fun ε hε => ?_⟩
  obtain ⟨w, hw, hleave⟩ := h (min (ε * s) ε) (lt_min (mul_pos hε hs) hε)
  have hwi : ∀ i, |w i| < min (ε * s) ε := fun i => (norm_le_pi_norm w i).trans_lt hw
  refine ⟨w 0 / s, w 1 / s, lam - w 2, ?_, ?_, ?_, fun E P D hsol hE hP hD => ?_⟩
  · rw [abs_div, abs_of_pos hs, div_lt_iff₀ hs]
    exact (hwi 0).trans_le (min_le_left _ _)
  · rw [abs_div, abs_of_pos hs, div_lt_iff₀ hs]
    exact (hwi 1).trans_le (min_le_left _ _)
  · rw [sub_sub_cancel_left, abs_neg]
    exact (hwi 2).trans_le (min_le_right _ _)
  have h0 : lorenzVariables γp γl lam E P D 0 = w := by
    funext i
    fin_cases i <;> simp [lorenzVariables, hE, hP, hD, ← hsdef, mul_div_cancel₀ _ hs.ne']
  obtain ⟨τ, hτ, hfar⟩ := hleave _
    ((isMaxwellBlochSolution_iff_isLorenzSolution hp hl).1 hsol) h0
  refine ⟨τ / γp, div_nonneg hτ hp.le, ?_⟩
  by_contra hc
  simp only [not_or, not_lt] at hc
  obtain ⟨c0, c1, c2⟩ := hc
  refine hfar.not_ge ((pi_norm_le_iff_of_nonneg hδ.le).2 fun i => ?_)
  have key : ∀ u : ℝ, |u| ≤ min (δ / s) δ → ‖s * u‖ ≤ δ := fun u hu => by
    rw [norm_eq_abs, abs_mul, abs_of_pos hs, ← le_div_iff₀' hs]
    exact hu.trans (min_le_left _ _)
  fin_cases i
  · exact key _ c0
  · exact key _ c1
  · change |lam - D (τ / γp)| ≤ δ
    rw [abs_sub_comm]
    exact c2.trans (min_le_right _ _)

/-- **The steady states**: the dark state `E = P = 0`, `D = λ`, and from `λ = 1` on the states of
laser light `P = E`, `E² = λ - 1`, `D = 1`. -/
theorem maxwellBloch_steady_iff (hκ : κ ≠ 0) (hp : γp ≠ 0) (hl : γl ≠ 0) (e p d : ℝ) :
    IsMaxwellBlochSolution κ γp γl lam (fun _ => e) (fun _ => p) (fun _ => d) ↔
      p = e ∧ ((e = 0 ∧ d = lam) ∨ (e ^ 2 = lam - 1 ∧ d = 1)) := by
  have key : IsMaxwellBlochSolution κ γp γl lam (fun _ => e) (fun _ => p) (fun _ => d) ↔
      -κ * (e - p) = 0 ∧ -γp * (p - e * d) = 0 ∧ -γl * (d - lam + e * p) = 0 := by
    have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici 0 0 self_mem_Ici
    constructor
    · intro h
      exact ⟨hu.eq_deriv _ (h.field 0 le_rfl) (hasDerivWithinAt_const _ _ _),
        hu.eq_deriv _ (h.polarization 0 le_rfl) (hasDerivWithinAt_const _ _ _),
        hu.eq_deriv _ (h.inversion 0 le_rfl) (hasDerivWithinAt_const _ _ _)⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩
      · rw [h1]; exact hasDerivWithinAt_const _ _ _
      · rw [h2]; exact hasDerivWithinAt_const _ _ _
      · rw [h3]; exact hasDerivWithinAt_const _ _ _
  rw [key]
  simp only [mul_eq_zero, neg_eq_zero, hκ, hp, hl, false_or, sub_eq_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩
    subst h1
    refine ⟨rfl, ?_⟩
    have h4 : e * (1 - d) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h4 with he | hd
    · rw [he, zero_mul, add_zero, sub_eq_zero] at h3
      exact .inl ⟨he, h3⟩
    · have hd1 : d = 1 := (sub_eq_zero.1 hd).symm
      rw [hd1] at h3
      exact .inr ⟨by linear_combination h3, hd1⟩
  · rintro ⟨rfl, ⟨he, hd⟩ | ⟨he, hd⟩⟩
    · rw [he, hd]
      exact ⟨rfl, by rw [zero_mul], by rw [sub_self, zero_mul, add_zero]⟩
    · rw [hd]
      exact ⟨rfl, (mul_one _).symm, by linear_combination he⟩

/-! ### The second threshold -/

/-- The characteristic polynomial of the equations of Lorenz at the state of laser light. -/
private theorem det_convection {σ r b ε : ℝ} (hr : 1 < r) (hb : 0 < b) (hε : ε ^ 2 = 1) (z : ℂ) :
    (z • (1 : Matrix (Fin 3) (Fin 3) ℂ)
        - (lorenzJacobian σ r b (lorenzConvection r b ε)).map (algebraMap ℝ ℂ)).det
      = z ^ 3 + ((σ + b + 1 : ℝ) : ℂ) * z ^ 2 + ((b * (r + σ) : ℝ) : ℂ) * z
        + ((2 * σ * b * (r - 1) : ℝ) : ℂ) := by
  set s := ε * √(b * (r - 1)) with hs
  have hs2 : (s : ℂ) ^ 2 = b * (r - 1) := by
    have h : s ^ 2 = b * (r - 1) := by
      rw [hs, mul_pow, hε, one_mul, sq_sqrt (mul_nonneg hb.le (sub_nonneg.2 hr.le))]
    exact_mod_cast h
  have hM : z • (1 : Matrix (Fin 3) (Fin 3) ℂ)
        - (lorenzJacobian σ r b (lorenzConvection r b ε)).map (algebraMap ℝ ℂ)
      = !![z + σ, -σ, 0; -1, z + 1, s; -s, -s, z + b] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lorenzJacobian, lorenzConvection, ← hs]
  rw [hM, det_fin_three]
  simp [-mul_eq_zero]
  linear_combination (z + 2 * σ) * hs2

/-- **The state of laser light is linearly stable** (all eigenvalues of the linearized equations of
Lorenz, which are those of the laser in units of `γ⊥`, have a negative real part) for every pump
if `κ ≤ γ⊥ + γ∥`, and else exactly below the second threshold. -/
theorem maxwellBloch_stable_iff (hκ : 0 < κ) (hp : 0 < γp) (hl : 0 < γl) (hlam : 1 < lam) {ε : ℝ}
    (hε : ε ^ 2 = 1) :
    (∀ z : ℂ, (z • (1 : Matrix (Fin 3) (Fin 3) ℂ)
        - (lorenzJacobian (κ / γp) lam (γl / γp) (lorenzConvection lam (γl / γp) ε)).map
          (algebraMap ℝ ℂ)).det = 0 → z.re < 0)
      ↔ (κ ≤ γp + γl ∨ lam < κ / γp * (κ / γp + γl / γp + 3) / (κ / γp - γl / γp - 1)) := by
  have hσ := div_pos hκ hp
  have hb := div_pos hl hp
  rw [lorenz_convection_eigenvalues_iff hσ hlam hb hε]
  set σ := κ / γp with hσd
  set b := γl / γp with hbd
  have e : σ - b - 1 = (κ - (γp + γl)) / γp := by
    rw [hσd, hbd]
    field_simp
    ring
  rcases le_or_gt κ (γp + γl) with h | h
  · have h1 : σ - b - 1 ≤ 0 := by
      rw [e]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hp.le
    refine iff_of_true ?_ (.inl h)
    have h2 := mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hlam.le) h1
    have h3 : 0 < σ * (σ + b + 3) := by positivity
    linarith
  · have h1 : 0 < σ - b - 1 := by
      rw [e]
      exact div_pos (sub_pos.2 h) hp
    rw [or_iff_right (not_le.2 h), lt_div_iff₀ h1]

/-- **Above the second threshold the state of laser light is unstable**: an eigenvalue has a
positive real part. -/
theorem maxwellBloch_unstable (hκ : 0 < κ) (hp : 0 < γp) (hl : 0 < γl) {ε : ℝ}
    (hε : ε ^ 2 = 1) (hbad : γp + γl < κ)
    (h2 : κ / γp * (κ / γp + γl / γp + 3) / (κ / γp - γl / γp - 1) < lam) :
    ∃ z : ℂ, (z • (1 : Matrix (Fin 3) (Fin 3) ℂ)
        - (lorenzJacobian (κ / γp) lam (γl / γp) (lorenzConvection lam (γl / γp) ε)).map
          (algebraMap ℝ ℂ)).det = 0 ∧ 0 < z.re := by
  have hσ := div_pos hκ hp
  have hb := div_pos hl hp
  set σ := κ / γp with hσd
  set b := γl / γp with hbd
  have h1 : 0 < σ - b - 1 := by
    have e : σ - b - 1 = (κ - (γp + γl)) / γp := by
      rw [hσd, hbd]
      field_simp
      ring
    rw [e]
    exact div_pos (sub_pos.2 hbad) hp
  -- the second threshold lies above the first
  have hlam : 1 < lam := by
    refine lt_of_le_of_lt ((one_le_div h1).2 ?_) h2
    have : 0 ≤ σ * (σ + b + 2) := by positivity
    linarith
  simp only [det_convection hlam hb hε]
  refine exists_re_pos_of_cubic (by positivity) (mul_pos hb (by linarith))
    (mul_pos (by positivity) (sub_pos.2 hlam)) ?_
  have h3 := mul_lt_mul_of_pos_left ((div_lt_iff₀ h1).1 h2) hb
  linear_combination h3

/-! ### Atoms that follow the field at once -/

/-- The field of a laser whose polarization and inversion are at every time at the values that the
field prescribes, `P' = D' = 0`. -/
structure IsAdiabaticSolution (κ lam : ℝ) (E P D : ℝ → ℝ) : Prop where
  /-- The equation of the field. -/
  field : ∀ t, 0 ≤ t → HasDerivWithinAt E (-κ * (E t - P t)) (Ici 0) t
  /-- The polarization follows at once. -/
  polarization : ∀ t, 0 ≤ t → P t = E t * D t
  /-- The inversion follows at once. -/
  inversion : ∀ t, 0 ≤ t → D t = lam - E t * P t

variable {t : ℝ}

/-- The inversion is saturated by the field, `D = λ/(1 + E²)`. -/
theorem IsAdiabaticSolution.inversion_eq (h : IsAdiabaticSolution κ lam E P D) (ht : 0 ≤ t) :
    D t = lam / (1 + E t ^ 2) := by
  rw [eq_div_iff (by positivity)]
  have h1 := h.inversion t ht
  rw [h.polarization t ht] at h1
  linear_combination h1

/-- **The field has a saturated gain**, `E' = κ (λ/(1 + E²) - 1) E`. -/
theorem IsAdiabaticSolution.hasDerivWithinAt (h : IsAdiabaticSolution κ lam E P D) (ht : 0 ≤ t) :
    HasDerivWithinAt E (κ * (lam / (1 + E t ^ 2) - 1) * E t) (Ici 0) t := by
  refine (h.field t ht).congr_deriv ?_
  rw [h.polarization t ht, h.inversion_eq ht]
  ring

end PhysicsMath.Optics.Lasers
