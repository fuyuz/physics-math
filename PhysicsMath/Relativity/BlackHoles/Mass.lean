module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import PhysicsMath.Relativity.BlackHoles.Geodesics

/-!
# The mass of the Schwarzschild spacetime

A body released at rest at the radius `r` falls with the coordinate acceleration
`d²r/dtime² = -c² r_s (r - r_s)/(2 r³)`. At large `r` this is `-c² r_s/(2 r²)`, which agrees with
Newtonian gravity `-G M/r²` exactly if `r_s = 2 G M/c²`. This identifies `r_s` with the mass `M`;
`G` and `M` are the constants of the Newtonian description that is compared with.

The radius `r` is the area coordinate, not the proper distance from the centre.

## Physical assumptions
- Free fall follows geodesics; bodies are timelike (see `Geodesics.lean`).

## Main results
- `coordinateRadialAcceleration_of_rest`
- `tendsto_sq_mul_acceleration`: `r² d²r/dtime² → -c² r_s/2`
- `newtonian_limit_iff`: the limit is `-G M` iff `r_s = 2 G M/c²`
- `exists_released_at_rest`: such motions exist

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §100
- R. M. Wald, *General Relativity*, §6.1, §6.2
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter Set PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General PhysicsMath.Relativity.Cosmology

namespace PhysicsMath.Relativity.BlackHoles

variable {rs c G M r : ℝ} {hrs : 0 ≤ rs} {x : ℝ → Fin 4 → ℝ} {s : Set ℝ} {l : ℝ}

/-- The **coordinate acceleration** `d²r/dtime²` of the worldline `x` at the parameter `λ`, where
`x⁰ = c · time`: `dr/dtime = c r'/t'`, and one more derivative gives `c² (r'/t')'/t'`. -/
noncomputable def coordinateRadialAcceleration (c : ℝ) (x : ℝ → Fin 4 → ℝ) (l : ℝ) : ℝ :=
  c ^ 2 * (deriv (fun l => deriv x l 1 / deriv x l 0) l / deriv x l 0)

/-- **A body at rest at `r`** has the coordinate acceleration `-c² r_s (r - r_s)/(2 r³)`. -/
theorem coordinateRadialAcceleration_of_rest
    (hx : IsGeodesicOn (schwarzschildMetric rs hrs) x s) (hl : l ∈ s) (ht : deriv x l 0 ≠ 0)
    (h1 : deriv x l 1 = 0) (h2 : deriv x l 2 = 0) (h3 : deriv x l 3 = 0) (c : ℝ) :
    coordinateRadialAcceleration c x l
      = -(c ^ 2 * rs * (x l 1 - rs) / (2 * x l 1 ^ 3)) := by
  obtain ⟨hr0, hrr, -, -⟩ := ne_zero_of_mem hrs (hx.mem_domain l hl)
  have hr := (hasDerivAt_velocity hx hl 1).fun_div (hasDerivAt_velocity hx hl 0) ht
  rw [coordinateRadialAcceleration, hr.deriv,
    geodesicTerm_schwarzschildMetric hrs (hx.mem_domain l hl)]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, h1, h2, h3]
  field_simp
  ring

/-- `r² · (-c² r_s (r - r_s)/(2 r³)) → -c² r_s/2` for `r → ∞`. -/
theorem tendsto_sq_mul_acceleration (c rs : ℝ) :
    Tendsto (fun r => r ^ 2 * -(c ^ 2 * rs * (r - rs) / (2 * r ^ 3))) atTop
      (𝓝 (-(c ^ 2 * rs / 2))) := by
  have h : Tendsto (fun r => -(c ^ 2 * rs / 2) * (1 - rs / r)) atTop
      (𝓝 (-(c ^ 2 * rs / 2) * (1 - 0))) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).const_mul _
  rw [sub_zero, mul_one] at h
  refine h.congr' ((eventually_ne_atTop 0).mono fun r hr => ?_)
  field_simp

/-- **Bodies can be released at rest** at every radius outside the horizon, with proper time as the
parameter. -/
theorem exists_released_at_rest (hrs : 0 ≤ rs) (hr : rs < r) :
    ∃ x : ℝ → Fin 4 → ℝ, ∃ ε > (0 : ℝ),
      IsGeodesicOn (schwarzschildMetric rs hrs) x (Ioo (-ε) ε) ∧ x 0 1 = r ∧
      deriv x 0 1 = 0 ∧ deriv x 0 2 = 0 ∧ deriv x 0 3 = 0 ∧
      deriv x 0 ⬝ᵥ ((schwarzschildMetric rs hrs).toFun (x 0) *ᵥ deriv x 0) = 1 := by
  have hf : 0 < 1 - rs / r := by
    rw [sub_pos, div_lt_one (lt_of_le_of_lt hrs hr)]
    exact hr
  have hy : (![0, r, Real.pi / 2, 0] : Fin 4 → ℝ) ∈ schwarzschildDomain rs :=
    ⟨hr, div_pos Real.pi_pos two_pos, half_lt_self Real.pi_pos⟩
  obtain ⟨x, ε, hε, hx, h0, h1⟩ := exists_isGeodesicOn (schwarzschildMetric rs hrs) hy
    (Pi.single 0 (Real.sqrt (1 - rs / r))⁻¹) 0
  rw [zero_sub, zero_add] at hx
  have hr1 : (![0, r, Real.pi / 2, 0] : Fin 4 → ℝ) 1 = r := rfl
  refine ⟨x, ε, hε, hx, by rw [h0, hr1], by simp [h1], by simp [h1], by simp [h1], ?_⟩
  rw [h0, h1, metric_schwarzschildMetric, hr1]
  simp only [Pi.single_eq_same, Fin.reduceEq, ne_eq, not_false_eq_true, Pi.single_eq_of_ne]
  rw [inv_pow, Real.sq_sqrt hf.le, mul_inv_cancel₀ hf.ne']
  ring

/-- **The mass of a Schwarzschild black hole**. Take for every large `r` a body at rest at `r`, at
the parameter `l r` of its geodesic `X r`. Then `r²` times its coordinate acceleration tends to
`-G M`, as in Newtonian gravity, if and only if `r_s = 2 G M/c²`. -/
theorem newtonian_limit_iff (hc : c ≠ 0) {X : ℝ → ℝ → Fin 4 → ℝ} {S : ℝ → Set ℝ} {L : ℝ → ℝ}
    (hX : ∀ᶠ r in atTop, IsGeodesicOn (schwarzschildMetric rs hrs) (X r) (S r) ∧ L r ∈ S r ∧
      X r (L r) 1 = r ∧ deriv (X r) (L r) 0 ≠ 0 ∧ deriv (X r) (L r) 1 = 0 ∧
      deriv (X r) (L r) 2 = 0 ∧ deriv (X r) (L r) 3 = 0) :
    Tendsto (fun r => r ^ 2 * coordinateRadialAcceleration c (X r) (L r)) atTop (𝓝 (-(G * M)))
      ↔ rs = 2 * G * M / c ^ 2 := by
  have hlim : Tendsto (fun r => r ^ 2 * coordinateRadialAcceleration c (X r) (L r)) atTop
      (𝓝 (-(c ^ 2 * rs / 2))) := by
    refine (tendsto_sq_mul_acceleration c rs).congr' (hX.mono fun r h => ?_)
    obtain ⟨hx, hl, hr, ht, h1, h2, h3⟩ := h
    dsimp only
    rw [coordinateRadialAcceleration_of_rest hx hl ht h1 h2 h3, hr]
  have hiff : -(c ^ 2 * rs / 2) = -(G * M) ↔ rs = 2 * G * M / c ^ 2 := by
    rw [neg_inj, eq_div_iff (pow_ne_zero 2 hc)]
    constructor <;> intro h
    · linear_combination 2 * h
    · linear_combination (1 / 2 : ℝ) * h
  rw [← hiff]
  exact ⟨fun h => tendsto_nhds_unique hlim h, fun h => h ▸ hlim⟩

end PhysicsMath.Relativity.BlackHoles
