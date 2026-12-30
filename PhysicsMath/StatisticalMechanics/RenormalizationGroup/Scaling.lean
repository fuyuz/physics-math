module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import PhysicsMath.Mathematics.HomogeneousFunctions

/-!
# The scaling laws of Widom and Kadanoff

Near a critical point the renormalization group multiplies the reduced temperature `τ` and the
field `h` by `b^{y_t}` and `b^{y_h}` when the scale of length changes by `b`, and the singular part
of the free energy per volume obeys `f(b^{y_t} τ, b^{y_h} h) = b^d f(τ, h)`. Then the free energy,
the magnetization `∂_h f` and the susceptibility `∂_h² f` are exactly power laws, with exponents
given by `d`, `y_t` and `y_h`. Hence the critical exponents are related: `α + 2β + γ = 2`,
`γ = β (δ - 1)` and, if the correlation length scales like a length, `d ν = 2 - α`.

On each side of the critical point, `τ = s t` with a fixed `s = ±1` and `t > 0`. An exponent `x`
of `F` means `log |F t| / log t → x` as `t → 0`, with `F ≠ 0` near `0`.

## Physical assumptions
The homogeneity of the singular part of the free energy is a hypothesis of the theorems, not a
postulate. It is derived for some models (`MeanFieldExponents.lean`), and it is what the
renormalization group suggests in general. The amplitudes are assumed not to vanish, so that the
exponents are defined.

## Main definitions
- `HasCriticalExponent F x`

## Main results
- `scaling_relations`: homogeneity implies `α + 2β + γ = 2` and `γ = β (δ - 1)` for the
  measured exponents
- `freeEnergy_exponent`: `2 - α = d / y_t`
- `specificHeat_exponent`: the same for the second derivative in `τ`
- `magnetization_exponent`: `β = (d - y_h) / y_t`
- `susceptibility_exponent`: `γ = (2 y_h - d) / y_t`
- `isotherm_exponent`: `1 / δ = (d - y_h) / y_h`
- `correlationLength_exponent`: `ν = 1 / y_t`
- `rushbrooke_equality`, `widom_relation`, `josephson_relation`: the single relations

## Not covered
Logarithmic corrections, corrections to scaling, the regular part of the free energy.

## References
- B. Widom, *Equation of state in the neighborhood of the critical point*, J. Chem. Phys. 43,
  3898 (1965)
- L. P. Kadanoff, *Scaling laws for Ising models near T_c*, Physics Physique Fizika 2, 263 (1966)
-/

@[expose] public section

open Real Set Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.RenormalizationGroup

/-- `F t` behaves like `t^x` for `t → 0+`, on a logarithmic scale. -/
def HasCriticalExponent (F : ℝ → ℝ) (x : ℝ) : Prop :=
  (∀ᶠ t in 𝓝[>] 0, F t ≠ 0) ∧ Tendsto (fun t => log |F t| / log t) (𝓝[>] 0) (𝓝 x)

theorem HasCriticalExponent.unique {F : ℝ → ℝ} {x y : ℝ} (hx : HasCriticalExponent F x)
    (hy : HasCriticalExponent F y) : x = y :=
  tendsto_nhds_unique hx.2 hy.2

/-- A power `A t^x` with `A ≠ 0` has the exponent `x`. -/
theorem hasCriticalExponent_of_eq_rpow {F : ℝ → ℝ} {A x : ℝ} (hA : A ≠ 0)
    (h : ∀ t, 0 < t → F t = t ^ x * A) : HasCriticalExponent F x := by
  refine ⟨eventually_mem_nhdsWithin.mono fun t ht => ?_, ?_⟩
  · rw [h t ht]
    exact mul_ne_zero (rpow_pos_of_pos ht _).ne' hA
  have h0 := ((tendsto_const_nhds (x := log |A|)).div_atBot tendsto_log_nhdsGT_zero).add_const x
  rw [zero_add] at h0
  refine h0.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
  have hl : log t ≠ 0 := (log_neg ht0 ht1).ne
  have hp := rpow_pos_of_pos ht0 x
  rw [h t ht0, abs_mul, abs_of_pos hp, log_mul hp.ne' (abs_ne_zero.2 hA), log_rpow ht0]
  field_simp
  ring

/-! ### The exponents of a homogeneous free energy -/

variable {f : ℝ → ℝ → ℝ} {yt yh d s : ℝ}

/-- The free energy at zero field: `f(s t, 0) = t^{2-α} f(s, 0)` with `2 - α = d / y_t`. -/
theorem freeEnergy_exponent (hf : IsHomogeneousOfDegree f yt yh d) (hyt : yt ≠ 0)
    (hA : f s 0 ≠ 0) : HasCriticalExponent (fun t => f (t * s) 0) (d / yt) :=
  hasCriticalExponent_of_eq_rpow hA fun _ ht => hf.apply_mul_zero hyt ht s

/-- The second derivative of `f(τ, 0)` in `τ`, the singular part of the heat capacity, behaves
like `|τ|^{-α}` with `-α = d / y_t - 2`, unless `d / y_t` is `0` or `1`. -/
theorem specificHeat_exponent (hf : IsHomogeneousOfDegree f yt yh d) (hA : f s 0 ≠ 0)
    (h0 : d / yt ≠ 0) (h1 : d / yt ≠ 1) :
    HasCriticalExponent (fun t => deriv (deriv fun τ => f τ 0) (t * s)) (d / yt - 2) := by
  have hyt : yt ≠ 0 := (div_ne_zero_iff.1 h0).2
  have hs : s ≠ 0 := by
    rintro rfl
    have h := hf.apply_mul_zero hyt two_pos 0
    rw [mul_zero] at h
    have h2 : (2 : ℝ) ^ (d / yt) ≠ 1 := fun h2 => by
      have := congrArg log h2
      rw [log_rpow two_pos, log_one, mul_eq_zero] at this
      exact this.elim h0 (log_pos one_lt_two).ne'
    exact h2 (mul_right_cancel₀ hA (by rw [one_mul, ← h]))
  set k := d / yt with hk
  have hpow : ∀ τ, 0 < τ / s → f τ 0 = (τ / s) ^ k * f s 0 := fun τ hτ => by
    conv_lhs => rw [← div_mul_cancel₀ τ hs]
    exact hf.apply_mul_zero hyt hτ s
  have hopen : IsOpen {τ : ℝ | 0 < τ / s} :=
    isOpen_lt continuous_const (continuous_id.div_const s)
  have hd1 : ∀ τ, 0 < τ / s →
      HasDerivAt (fun τ => f τ 0) (k * (τ / s) ^ (k - 1) * s⁻¹ * f s 0) τ := fun τ hτ => by
    have h := ((hasDerivAt_rpow_const (p := k) (Or.inl hτ.ne')).comp τ
      ((hasDerivAt_id τ).div_const s)).mul_const (f s 0)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv (by rw [one_div])
    filter_upwards [hopen.mem_nhds hτ] with x hx using hpow x hx
  refine hasCriticalExponent_of_eq_rpow (A := k * (k - 1) * s⁻¹ ^ 2 * f s 0) ?_ fun t ht => ?_
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.2 h1))
      (pow_ne_zero 2 (inv_ne_zero hs))) hA
  have hts : t * s / s = t := mul_div_cancel_right₀ t hs
  have hτ : 0 < t * s / s := by rwa [hts]
  have h2 := (((hasDerivAt_rpow_const (p := k - 1) (Or.inl hτ.ne')).comp (t * s)
    ((hasDerivAt_id (t * s)).div_const s)).const_mul k).mul_const s⁻¹ |>.mul_const (f s 0)
  have h3 : HasDerivAt (deriv fun τ => f τ 0)
      (k * ((k - 1) * (t * s / s) ^ (k - 1 - 1) * (1 / s)) * s⁻¹ * f s 0) (t * s) := by
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hτ] with x hx using (hd1 x hx).deriv
  rw [h3.deriv, hts, show k - 1 - 1 = k - 2 by ring]
  ring

/-- **The magnetization**: `∂_h f(s t, 0) = t^β ∂_h f(s, 0)` with `β = (d - y_h) / y_t`. The
derivative is the one from positive fields, so that a spontaneous magnetization is allowed. -/
theorem magnetization_exponent (hf : IsHomogeneousOfDegree f yt yh d) (hyt : yt ≠ 0)
    {m₀ : ℝ} (h0 : HasDerivWithinAt (f s) m₀ (Ici 0) 0) (hA : m₀ ≠ 0) {M : ℝ → ℝ}
    (hM : ∀ t, 0 < t → HasDerivWithinAt (f (t * s)) (M t) (Ici 0) 0) :
    HasCriticalExponent M ((d - yh) / yt) := by
  refine hasCriticalExponent_of_eq_rpow hA fun t ht => ?_
  exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ (hM t ht)
    (hf.hasDerivWithinAt_snd hyt ht (fun c hc x hx => mul_nonneg hc.le hx) (by rwa [mul_zero]))

/-- **The susceptibility**: `∂_h² f(s t, 0) = t^{-γ} ∂_h² f(s, 0)` with
`γ = (2 y_h - d) / y_t`. -/
theorem susceptibility_exponent (hf : IsHomogeneousOfDegree f yt yh d) (hyt : yt ≠ 0)
    {m : ℝ → ℝ} {χ₀ : ℝ} (hm : ∀ h ∈ Ici (0 : ℝ), HasDerivWithinAt (f s) (m h) (Ici 0) h)
    (hχ : HasDerivWithinAt m χ₀ (Ici 0) 0) (hA : χ₀ ≠ 0) {M : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    (hM : ∀ t, 0 < t → ∀ h ∈ Ici (0 : ℝ), HasDerivWithinAt (f (t * s)) (M t h) (Ici 0) h)
    (hX : ∀ t, 0 < t → HasDerivWithinAt (M t) (X t) (Ici 0) 0) :
    HasCriticalExponent X ((d - 2 * yh) / yt) := by
  refine hasCriticalExponent_of_eq_rpow hA fun t ht => ?_
  exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ (hX t ht)
    (hf.hasDerivWithinAt_snd_snd hyt ht (fun c hc x hx => mul_nonneg hc.le hx) self_mem_Ici
      (uniqueDiffOn_Ici 0) hm (hM t ht) hχ)

/-- **The critical isotherm**: `∂_h f(0, h) = h^{1/δ} ∂_h f(0, 1)` with
`1 / δ = d / y_h - 1`. -/
theorem isotherm_exponent (hf : IsHomogeneousOfDegree f yt yh d) (hyh : yh ≠ 0)
    {m₀ : ℝ} (h1 : HasDerivAt (f 0) m₀ 1) (hA : m₀ ≠ 0) {M : ℝ → ℝ}
    (hM : ∀ h, 0 < h → HasDerivAt (f 0) (M h) h) :
    HasCriticalExponent M (d / yh - 1) := by
  refine hasCriticalExponent_of_eq_rpow hA fun t ht => ?_
  have h := hf.hasDerivAt_snd_axis hyh ht h1
  rw [mul_one] at h
  exact (hM t ht).unique h

/-- **The correlation length** `ξ(b^{y_t} τ) = ξ(τ) / b` has the exponent `-ν` with
`ν = 1 / y_t`. -/
theorem correlationLength_exponent {ξ : ℝ → ℝ} (hyt : yt ≠ 0)
    (hξ : ∀ b : ℝ, 0 < b → ∀ τ, ξ (b ^ yt * τ) = ξ τ / b) (hA : ξ s ≠ 0) :
    HasCriticalExponent (fun t => ξ (t * s)) (-yt⁻¹) := by
  refine hasCriticalExponent_of_eq_rpow hA fun t ht => ?_
  have h := hξ (t ^ yt⁻¹) (rpow_pos_of_pos ht _) s
  rw [← rpow_mul ht.le, inv_mul_cancel₀ hyt, rpow_one] at h
  rw [h, rpow_neg ht.le]
  ring

/-! ### The relations between the exponents -/

/-- **Rushbrooke's relation as an equality**, `α + 2β + γ = 2`: for any measured exponents of the
free energy, magnetization and susceptibility of a homogeneous free energy. -/
theorem rushbrooke_equality {F M X : ℝ → ℝ} {α β γ : ℝ} (hα : HasCriticalExponent F (2 - α))
    (hβ : HasCriticalExponent M β) (hγ : HasCriticalExponent X (-γ))
    (hF : HasCriticalExponent F (d / yt)) (hM : HasCriticalExponent M ((d - yh) / yt))
    (hX : HasCriticalExponent X ((d - 2 * yh) / yt)) : α + 2 * β + γ = 2 := by
  have h1 := hα.unique hF
  have h2 := hβ.unique hM
  have h3 := hγ.unique hX
  have h : -(d / yt) + 2 * ((d - yh) / yt) - (d - 2 * yh) / yt = 0 := by ring
  linarith

/-- **Widom's relation** `γ = β (δ - 1)`. -/
theorem widom_relation {M X N : ℝ → ℝ} {β γ δ : ℝ} (hβ : HasCriticalExponent M β)
    (hγ : HasCriticalExponent X (-γ)) (hδ : HasCriticalExponent N δ⁻¹)
    (hM : HasCriticalExponent M ((d - yh) / yt))
    (hX : HasCriticalExponent X ((d - 2 * yh) / yt)) (hN : HasCriticalExponent N (d / yh - 1))
    (hyh : yh ≠ 0) (hdy : d ≠ yh) : γ = β * (δ - 1) := by
  have h2 := hβ.unique hM
  have h3 := hγ.unique hX
  have h4 : δ = yh / (d - yh) := by
    rw [← inv_inv δ, hδ.unique hN, div_sub_one hyh, inv_div]
  have hne : d - yh ≠ 0 := sub_ne_zero.2 hdy
  have h : (d - yh) / yt * (yh / (d - yh) - 1) = -((d - 2 * yh) / yt) := by
    rw [div_sub_one hne, div_mul_div_comm, mul_comm yt, mul_div_mul_left _ _ hne, ← neg_div]
    ring
  rw [h2, h4, h]
  linarith

/-- **The scaling laws from homogeneity**: on a side `s` of the critical point let `α, β, γ` be
measured exponents of the free energy, of the derivative `M` with respect to the field and of its
derivative `X`, and `δ` that of the critical isotherm `N`. Then `α + 2β + γ = 2` and
`γ = β (δ - 1)`. The other hypotheses say that the derivatives of `f` exist and that the
amplitudes do not vanish. -/
theorem scaling_relations (hf : IsHomogeneousOfDegree f yt yh d) (hyt : yt ≠ 0) (hyh : yh ≠ 0)
    (hdy : d ≠ yh) (hA : f s 0 ≠ 0) {m : ℝ → ℝ} {χ₀ n₀ : ℝ}
    (hm : ∀ h ∈ Ici (0 : ℝ), HasDerivWithinAt (f s) (m h) (Ici 0) h) (hm0 : m 0 ≠ 0)
    (hχ : HasDerivWithinAt m χ₀ (Ici 0) 0) (hχ0 : χ₀ ≠ 0)
    (hn : HasDerivAt (f 0) n₀ 1) (hn0 : n₀ ≠ 0) {M : ℝ → ℝ → ℝ} {X N : ℝ → ℝ}
    (hM : ∀ t, 0 < t → ∀ h ∈ Ici (0 : ℝ), HasDerivWithinAt (f (t * s)) (M t h) (Ici 0) h)
    (hX : ∀ t, 0 < t → HasDerivWithinAt (M t) (X t) (Ici 0) 0)
    (hN : ∀ h, 0 < h → HasDerivAt (f 0) (N h) h) {α β γ δ : ℝ}
    (hα : HasCriticalExponent (fun t => f (t * s) 0) (2 - α))
    (hβ : HasCriticalExponent (fun t => M t 0) β) (hγ : HasCriticalExponent X (-γ))
    (hδ : HasCriticalExponent N δ⁻¹) : α + 2 * β + γ = 2 ∧ γ = β * (δ - 1) := by
  have hF := freeEnergy_exponent hf hyt hA
  have hMe := magnetization_exponent hf hyt (hm 0 self_mem_Ici) hm0
    (M := fun t => M t 0) fun t ht => hM t ht 0 self_mem_Ici
  have hXe := susceptibility_exponent hf hyt hm hχ hχ0 hM hX
  have hNe := isotherm_exponent hf hyh hn hn0 hN
  exact ⟨rushbrooke_equality hα hβ hγ hF hMe hXe,
    widom_relation hβ hγ hδ hMe hXe hNe hyh hdy⟩

/-- **Josephson's relation** `d ν = 2 - α`. -/
theorem josephson_relation {F L : ℝ → ℝ} {α ν : ℝ} (hα : HasCriticalExponent F (2 - α))
    (hν : HasCriticalExponent L (-ν)) (hF : HasCriticalExponent F (d / yt))
    (hL : HasCriticalExponent L (-yt⁻¹)) : d * ν = 2 - α := by
  rw [hα.unique hF, neg_injective (hν.unique hL), div_eq_mul_inv]

end PhysicsMath.StatisticalMechanics.RenormalizationGroup
