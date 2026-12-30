module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import PhysicsMath.Elasticity.Statics.Kolosov

/-!
# The edge dislocation

The edge dislocation with the Burgers vector `(b, 0, 0)` along the `z` axis, in plane strain:
`u_x = (b/2π)(θ + x y/(2(1-ν) r²))`,
`u_y = -(b/2π)((1-2ν)/(4(1-ν)) log r² + (x² - y²)/(4(1-ν) r²))`.
It is an equilibrium, its stresses are single valued and fall off as `1/r`, and the displacement
jumps by `b` once around the axis. A second edge dislocation on a parallel glide plane is pushed
along it by `b' σ_xy`, which vanishes directly above (`x = 0`) and at `45°` (`x = ±y`). Above each
other is the stable position for equal signs: dislocations line up into walls.

## Physical assumptions
- Linear isotropic elasticity (`Linear/Postulates.lean`), plane strain.

## Main definitions
- `edgePhi`, `edgePsi`: the potentials, with `edgeStrength lam mu b = mu b/(2π(1-ν))`
- `edgeDisp lam mu b z₀`, the branch of the displacement near `z₀`

## Main results
- `edgeDisp_apply`: the displacement field above
- `isEquilibriumAt_edgeDisp`, `stress_edgeDisp`
- `tendsto_edgeDisp_cut`: the Burgers vector `(b, 0, 0)`
- `edge_glide_force`, `edge_glide_restoring`, `edge_glide_repelling`

## Not covered
The core, and climb.

## References
- V. Volterra, *Sur l'équilibre des corps élastiques multiplement connexes*, Ann. Sci. Éc. Norm.
  Supér. **24**, 401 (1907)
- G. I. Taylor, *The Mechanism of Plastic Deformation of Crystals. Part I. Theoretical*,
  Proc. R. Soc. Lond. A **145**, 362 (1934)
-/

@[expose] public section

open Complex Filter Set PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.Elasticity.Linear PhysicsMath.Elasticity.Statics
open Real hiding log
open scoped Topology ComplexConjugate

namespace PhysicsMath.Elasticity.Dislocations

variable {b b' lam mu X Y : ℝ} {z z₀ : ℂ} {x : Event}

/-- The strength `D = mu b/(2π(1-ν))` of the stress field of an edge dislocation, with Poisson's
ratio `ν = lam/(2(lam + mu))`. -/
noncomputable def edgeStrength (lam mu b : ℝ) : ℝ :=
  mu * b / (2 * π * (1 - lam / (2 * (lam + mu))))

/-- The first potential `-(i D/2) log (z/z₀)`. -/
noncomputable def edgePhi (D : ℝ) (z₀ z : ℂ) : ℂ := -(I * D / 2) * log (z / z₀)

/-- The second potential `(i D/2) log (z/z₀)`. -/
noncomputable def edgePsi (D : ℝ) (z₀ z : ℂ) : ℂ := I * D / 2 * log (z / z₀)

/-- The displacement of an edge dislocation near `z₀`. -/
noncomputable def edgeDisp (lam mu b : ℝ) (z₀ : ℂ) : VectorField :=
  kolosovDisp lam mu (edgePhi (edgeStrength lam mu b) z₀) (edgePsi (edgeStrength lam mu b) z₀)

private theorem hasDerivAt_log_div (hz₀ : z₀ ≠ 0) (hz : z / z₀ ∈ slitPlane) :
    HasDerivAt (fun w => log (w / z₀)) z⁻¹ z := by
  have hz' : z ≠ 0 := fun h => by simp [h] at hz
  refine (((hasDerivAt_id z).div_const z₀).clog (by simpa using hz)).congr_deriv ?_
  simp only [id]
  field_simp

private theorem isOpen_branch (z₀ : ℂ) : IsOpen {w : ℂ | w / z₀ ∈ slitPlane} :=
  isOpen_slitPlane.preimage (continuous_id.div_const z₀)

private theorem differentiableOn_edge (D : ℝ) (hz₀ : z₀ ≠ 0) :
    DifferentiableOn ℂ (edgePhi D z₀) {w | w / z₀ ∈ slitPlane} ∧
      DifferentiableOn ℂ (edgePsi D z₀) {w | w / z₀ ∈ slitPlane} :=
  ⟨fun _ hw => ((hasDerivAt_log_div hz₀ hw).const_mul _).differentiableAt.differentiableWithinAt,
    fun _ hw => ((hasDerivAt_log_div hz₀ hw).const_mul _).differentiableAt.differentiableWithinAt⟩

/-- **The edge dislocation is in equilibrium** off its axis. -/
theorem isEquilibriumAt_edgeDisp (h : lam + mu ≠ 0) (hz₀ : z₀ ≠ 0)
    (hx : complexCoord x / z₀ ∈ slitPlane) (b : ℝ) :
    IsEquilibriumAt lam mu (edgeDisp lam mu b z₀) x :=
  isEquilibriumAt_kolosovDisp h (differentiableOn_edge _ hz₀).1 (differentiableOn_edge _ hz₀).2
    (isOpen_branch z₀) hx

/-- **The stresses of an edge dislocation**: `σ_xx = -D y (3x² + y²)/r⁴`,
`σ_yy = D y (x² - y²)/r⁴`, `σ_xy = D x (x² - y²)/r⁴`. -/
theorem stress_edgeDisp (hmu : mu ≠ 0) (h : lam + mu ≠ 0) (hz₀ : z₀ ≠ 0)
    (hx : complexCoord x / z₀ ∈ slitPlane) (b : ℝ) :
    let D := edgeStrength lam mu b
    let r4 := (x 1 ^ 2 + x 2 ^ 2) ^ 2
    stress lam mu (edgeDisp lam mu b z₀) x 0 0 = -(D * x 2 * (3 * x 1 ^ 2 + x 2 ^ 2)) / r4 ∧
      stress lam mu (edgeDisp lam mu b z₀) x 1 1 = D * x 2 * (x 1 ^ 2 - x 2 ^ 2) / r4 ∧
      stress lam mu (edgeDisp lam mu b z₀) x 0 1 = D * x 1 * (x 1 ^ 2 - x 2 ^ 2) / r4 := by
  intro D r4
  set z := complexCoord x with hz
  have hz' : z ≠ 0 := fun e => by simp [e] at hx
  obtain ⟨h00, h11, h01, -⟩ := stress_kolosovDisp hmu h (differentiableOn_edge D hz₀).1
    (differentiableOn_edge D hz₀).2 (isOpen_branch z₀) hx
  have d1 : ∀ w, w / z₀ ∈ slitPlane → deriv (edgePhi D z₀) w = -(I * D / 2) * w⁻¹ :=
    fun w hw => ((hasDerivAt_log_div hz₀ hw).const_mul _).deriv
  have d2 : deriv (deriv (edgePhi D z₀)) z = I * D / 2 * (z ^ 2)⁻¹ := by
    have e : deriv (edgePhi D z₀) =ᶠ[𝓝 z] fun w => -(I * D / 2) * w⁻¹ :=
      ((isOpen_branch z₀).eventually_mem hx).mono d1
    rw [e.deriv_eq, ((hasDerivAt_inv hz').const_mul _).deriv]
    ring
  have d3 : deriv (edgePsi D z₀) z = I * D / 2 * z⁻¹ :=
    ((hasDerivAt_log_div hz₀ hx).const_mul _).deriv
  have hr : normSq z = x 1 ^ 2 + x 2 ^ 2 := by
    rw [hz, complexCoord_apply, normSq_add_mul_I]
  have hr0 : x 1 ^ 2 + x 2 ^ 2 ≠ 0 := hr ▸ (normSq_pos.2 hz').ne'
  have hre : z.re = x 1 := by simp [hz, complexCoord_apply]
  have him : z.im = x 2 := by simp [hz, complexCoord_apply]
  have hΦ : (deriv (edgePhi D z₀) z).re = -(D * x 2) / (2 * (x 1 ^ 2 + x 2 ^ 2)) := by
    have e : (-(I * D / 2) * z⁻¹).re = D / 2 * (z⁻¹).im := by
      simp [mul_re, mul_im]
    rw [d1 z hx, e, inv_im, him, hr]
    field_simp
  have hΨ : kolosovPsi (edgePhi D z₀) (edgePsi D z₀) z
      = ⟨2 * D * x 1 ^ 2 * x 2 / r4, D * x 1 * (x 1 ^ 2 - x 2 ^ 2) / r4⟩ := by
    have hzc : z = x 1 + x 2 * I := by rw [hz, complexCoord_apply]
    have hzc' : conj z = x 1 - x 2 * I := by
      rw [hzc, map_add, map_mul, conj_ofReal, conj_ofReal, conj_I]
      ring
    have hmk : (⟨2 * D * x 1 ^ 2 * x 2 / r4, D * x 1 * (x 1 ^ 2 - x 2 ^ 2) / r4⟩ : ℂ)
        = (2 * D * x 1 ^ 2 * x 2 + D * x 1 * (x 1 ^ 2 - x 2 ^ 2) * I)
          / ((x 1 ^ 2 + x 2 ^ 2 : ℝ) : ℂ) ^ 2 := by
      rw [mk_eq_add_mul_I]
      simp only [r4]
      push_cast
      ring
    have hr' : ((x 1 ^ 2 + x 2 ^ 2 : ℝ) : ℂ) = z * conj z := by
      rw [mul_conj, hr]
    have hr0' : ((x 1 ^ 2 + x 2 ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hr0
    have hc0 : conj z ≠ 0 := by simpa using hz'
    rw [kolosovPsi, d2, d3, hmk, hr', eq_div_iff (pow_ne_zero 2 (mul_ne_zero hz' hc0))]
    field_simp
    rw [hzc', hzc]
    ring_nf
    simp only [I_sq, I_pow_three]
    ring
  unfold edgeDisp
  rw [h00, h11, h01]
  simp only [← hz, D] at *
  rw [hΦ, hΨ]
  simp only [r4]
  refine ⟨?_, ?_, trivial⟩ <;> field_simp <;> ring

/-- **The displacement field** of the edge dislocation, `θ = arg (z/z₀)` and `r = |z/z₀|`. -/
theorem edgeDisp_apply (hmu : mu ≠ 0) (h : lam + mu ≠ 0) (h2 : lam + 2 * mu ≠ 0)
    (hz₀ : z₀ ≠ 0) (hx : complexCoord x / z₀ ∈ slitPlane) (b : ℝ) :
    let ν := lam / (2 * (lam + mu))
    let θ := (log (complexCoord x / z₀)).im
    let l := (log (complexCoord x / z₀)).re
    let r2 := x 1 ^ 2 + x 2 ^ 2
    edgeDisp lam mu b z₀ x
      = ![b / (2 * π) * (θ + x 1 * x 2 / (2 * (1 - ν) * r2)),
        -(b / (2 * π)) * ((1 - 2 * ν) / (2 * (1 - ν)) * l
          + (x 1 ^ 2 - x 2 ^ 2) / (4 * (1 - ν) * r2)), 0] := by
  intro ν θ l r2
  set z := complexCoord x with hz
  have hz' : z ≠ 0 := fun e => by simp [e] at hx
  have hr : normSq z = r2 := by rw [hz, complexCoord_apply, normSq_add_mul_I]
  have hr0 : r2 ≠ 0 := hr ▸ (normSq_pos.2 hz').ne'
  have hre : z.re = x 1 := by simp [hz, complexCoord_apply]
  have him : z.im = x 2 := by simp [hz, complexCoord_apply]
  set D := edgeStrength lam mu b with hD
  set κ := (lam + 3 * mu) / (lam + mu) with hκ
  have hf : kolosovFun κ (edgePhi D z₀) (edgePsi D z₀) z
      = ⟨D * ((κ + 1) / 2 * θ + x 1 * x 2 / r2),
        -D * ((κ - 1) / 2 * l + (x 1 ^ 2 - x 2 ^ 2) / (2 * r2))⟩ := by
    have d1 : deriv (edgePhi D z₀) z = -(I * D / 2) * z⁻¹ :=
      ((hasDerivAt_log_div hz₀ hx).const_mul _).deriv
    have hinv : (conj z)⁻¹ = z * (r2 : ℂ)⁻¹ := by
      rw [inv_def, conj_conj, normSq_conj, hr, ofReal_inv]
    have e : z * conj (-(I * D / 2) * z⁻¹) = I * D / 2 * (z * z) * (r2 : ℂ)⁻¹ := by
      rw [map_mul, map_neg, map_div₀, map_mul, conj_I, conj_ofReal, map_inv₀, hinv, map_ofNat]
      ring
    have eψ : conj (edgePsi D z₀ z) = -(I * D / 2) * conj (log (z / z₀)) := by
      rw [edgePsi, map_mul, map_div₀, map_mul, conj_I, conj_ofReal, map_ofNat]
      ring
    have hL : log (z / z₀) = l + θ * I := (re_add_im _).symm
    have hzc : z = x 1 + x 2 * I := by rw [hz, complexCoord_apply]
    rw [kolosovFun, d1, e, eψ, edgePhi, hL, map_add, map_mul, conj_ofReal, conj_ofReal, conj_I,
      mk_eq_add_mul_I]
    rw [hzc]
    push_cast
    ring_nf
    simp only [I_sq, I_pow_three]
    ring
  have hν : 1 - ν = (lam + 2 * mu) / (2 * (lam + mu)) := by
    simp only [ν]
    field_simp
    ring
  have hD' : D = mu * b * (lam + mu) / (π * (lam + 2 * mu)) := by
    rw [hD, edgeStrength, show 1 - lam / (2 * (lam + mu)) = 1 - ν from rfl, hν]
    field_simp
  have hν' : 1 - 2 * ν = mu / (lam + mu) := by
    simp only [ν]
    field_simp
    ring
  have h3 : lam + mu * 2 ≠ 0 := by rwa [mul_comm]
  funext i
  fin_cases i
  · change (kolosovFun _ (edgePhi D z₀) (edgePsi D z₀) z).re / (2 * mu) = _
    rw [hf]
    change _ / (2 * mu) = b / (2 * π) * (θ + x 1 * x 2 / (2 * (1 - ν) * r2))
    rw [hD', hν, hκ]
    field_simp
    ring
  · change (kolosovFun _ (edgePhi D z₀) (edgePsi D z₀) z).im / (2 * mu) = _
    rw [hf]
    change _ / (2 * mu) = -(b / (2 * π)) * ((1 - 2 * ν) / (2 * (1 - ν)) * l
      + (x 1 ^ 2 - x 2 ^ 2) / (4 * (1 - ν) * r2))
    rw [hD', hν, hν', hκ]
    field_simp
    ring
  · rfl

/-- **The Burgers vector is `(b, 0, 0)`**: going once around the axis on a circle, from just above
`-π` to just below `π`, `u_x` grows by `b`, and `u_y` returns to its value. -/
theorem tendsto_edgeDisp_cut (hmu : mu ≠ 0) (h : lam + mu ≠ 0) (h2 : lam + 2 * mu ≠ 0)
    {r : ℝ} (hr : 0 < r) (b : ℝ) :
    let u := fun (θ : ℝ) (i : Fin 3) =>
      edgeDisp lam mu b 1 ![0, r * Real.cos θ, r * Real.sin θ, 0] i
    ∃ v : ℝ, Tendsto (fun θ => u θ 0) (𝓝[<] π) (𝓝 (b / 2))
      ∧ Tendsto (fun θ => u θ 0) (𝓝[>] (-π)) (𝓝 (-(b / 2)))
      ∧ Tendsto (fun θ => u θ 1) (𝓝[<] π) (𝓝 v)
      ∧ Tendsto (fun θ => u θ 1) (𝓝[>] (-π)) (𝓝 v) := by
  intro u
  set ν := lam / (2 * (lam + mu)) with hν
  set U : ℝ → ℝ := fun θ => b / (2 * π)
    * (θ + Real.cos θ * Real.sin θ / (2 * (1 - ν))) with hU
  set V : ℝ → ℝ := fun θ => -(b / (2 * π)) * ((1 - 2 * ν) / (2 * (1 - ν)) * Real.log r
    + (Real.cos θ ^ 2 - Real.sin θ ^ 2) / (4 * (1 - ν))) with hV
  have key : ∀ θ ∈ Ioo (-π) π, u θ 0 = U θ ∧ u θ 1 = V θ := by
    intro θ hθ
    set p : Event := ![0, r * Real.cos θ, r * Real.sin θ, 0] with hp
    have hc : complexCoord p / 1 = r * exp (θ * I) := by
      rw [div_one, complexCoord_apply, exp_mul_I]
      simp [hp]
      ring
    have hlog : log (r * exp (θ * I)) = Real.log r + θ * I := by
      rw [log_ofReal_mul hr (exp_ne_zero _), log_exp (by simpa using hθ.1)
        (by simpa using hθ.2.le)]
    have hslit : complexCoord p / 1 ∈ slitPlane := by
      rw [hc, mem_slitPlane_iff_arg]
      refine ⟨?_, mul_ne_zero (ofReal_ne_zero.2 hr.ne') (exp_ne_zero _)⟩
      rw [arg_ofReal_mul hr, arg_exp_mul_I, (toIocMod_eq_self _).2
        ⟨hθ.1, by linarith [hθ.2]⟩]
      exact hθ.2.ne
    have hu := edgeDisp_apply hmu h h2 one_ne_zero hslit b
    have h1 : p 1 = r * Real.cos θ := by simp [hp]
    have h2' : p 2 = r * Real.sin θ := by simp [hp]
    have hrr : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
    simp only [hc, hlog, h1, h2', hrr, ← hν] at hu
    have hr0 := hr.ne'
    have him : (Real.log r + θ * I : ℂ).im = θ := by simp
    have hre : (Real.log r + θ * I : ℂ).re = Real.log r := by simp
    have q1 : r * Real.cos θ * (r * Real.sin θ) / (2 * (1 - ν) * r ^ 2)
        = Real.cos θ * Real.sin θ / (2 * (1 - ν)) := by
      rw [show r * Real.cos θ * (r * Real.sin θ) = Real.cos θ * Real.sin θ * r ^ 2 by ring,
        mul_div_mul_right _ _ (pow_ne_zero 2 hr0)]
    have q2 : ((r * Real.cos θ) ^ 2 - (r * Real.sin θ) ^ 2) / (4 * (1 - ν) * r ^ 2)
        = (Real.cos θ ^ 2 - Real.sin θ ^ 2) / (4 * (1 - ν)) := by
      rw [show (r * Real.cos θ) ^ 2 - (r * Real.sin θ) ^ 2
          = (Real.cos θ ^ 2 - Real.sin θ ^ 2) * r ^ 2 by ring,
        mul_div_mul_right _ _ (pow_ne_zero 2 hr0)]
    rw [him, hre, q1, q2] at hu
    exact ⟨congrFun hu 0, congrFun hu 1⟩
  have hUc : Continuous U := by
    rw [hU]
    fun_prop
  have hVc : Continuous V := by
    rw [hV]
    fun_prop
  have hl : ∀ᶠ θ in 𝓝[<] π, θ ∈ Ioo (-π) π := Ioo_mem_nhdsLT (by linarith [pi_pos])
  have hg : ∀ᶠ θ in 𝓝[>] (-π), θ ∈ Ioo (-π) π := Ioo_mem_nhdsGT (by linarith [pi_pos])
  have hU1 : U π = b / 2 := by
    have := pi_ne_zero
    simp only [hU, Real.sin_pi, mul_zero, zero_div, add_zero]
    field_simp
  have hU2 : U (-π) = -(b / 2) := by
    have := pi_ne_zero
    simp only [hU, Real.sin_neg, Real.sin_pi, neg_zero, mul_zero, zero_div, add_zero]
    field_simp
  have hV2 : V (-π) = V π := by simp [hV]
  refine ⟨V π, ?_, ?_, ?_, ?_⟩
  · rw [← hU1]
    exact (hUc.continuousWithinAt).congr' (hl.mono fun θ hθ => ((key θ hθ).1).symm)
  · rw [← hU2]
    exact (hUc.continuousWithinAt).congr' (hg.mono fun θ hθ => ((key θ hθ).1).symm)
  · exact (hVc.continuousWithinAt).congr' (hl.mono fun θ hθ => ((key θ hθ).2).symm)
  · rw [← hV2]
    exact (hVc.continuousWithinAt).congr' (hg.mono fun θ hθ => ((key θ hθ).2).symm)

/-! ### Two edge dislocations -/

/-- **The glide force** `b' σ_xy` on a second edge dislocation with the Burgers vector `b'` at
`(X, Y)`: `b' D X (X² - Y²)/r⁴`. -/
theorem edge_glide_force (hmu : mu ≠ 0) (h : lam + mu ≠ 0) (hz₀ : z₀ ≠ 0)
    (hx : complexCoord x / z₀ ∈ slitPlane) (b b' : ℝ) :
    b' * stress lam mu (edgeDisp lam mu b z₀) x 0 1
      = b' * edgeStrength lam mu b * x 1 * (x 1 ^ 2 - x 2 ^ 2) / (x 1 ^ 2 + x 2 ^ 2) ^ 2 := by
  rw [(stress_edgeDisp hmu h hz₀ hx b).2.2]
  ring

private theorem edgeStrength_mul_pos (hmu : 0 < mu) (h : 0 < lam + mu) (hb : 0 < b * b') :
    0 < b' * edgeStrength lam mu b := by
  have hν : 0 < 1 - lam / (2 * (lam + mu)) := by
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  have h1 : b' * edgeStrength lam mu b
      = mu * (b * b') / (2 * π * (1 - lam / (2 * (lam + mu)))) := by
    unfold edgeStrength
    ring
  rw [h1]
  exact div_pos (mul_pos hmu hb) (by positivity)

/-- **Stable above each other**: for equal signs and `0 < |X| < |Y|` the glide force pushes the
second dislocation back to `X = 0`. -/
theorem edge_glide_restoring (hmu : 0 < mu) (h : 0 < lam + mu) (hb : 0 < b * b') (hX : X ≠ 0)
    (hXY : |X| < |Y|) :
    X * (b' * edgeStrength lam mu b * X * (X ^ 2 - Y ^ 2) / (X ^ 2 + Y ^ 2) ^ 2) < 0 := by
  have h1 : X ^ 2 - Y ^ 2 < 0 := sub_neg.2 (sq_lt_sq.2 hXY)
  have h2 : 0 < X ^ 2 := by positivity
  have h3 : 0 < X ^ 2 + Y ^ 2 := by positivity
  rw [mul_div_assoc', show X * (b' * edgeStrength lam mu b * X * (X ^ 2 - Y ^ 2))
    = b' * edgeStrength lam mu b * X ^ 2 * (X ^ 2 - Y ^ 2) by ring]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (edgeStrength_mul_pos hmu h hb) h2) h1) (by positivity)

/-- Beyond `45°`, `|Y| < |X|`, two edge dislocations of equal signs repel along the glide plane. -/
theorem edge_glide_repelling (hmu : 0 < mu) (h : 0 < lam + mu) (hb : 0 < b * b')
    (hXY : |Y| < |X|) :
    0 < X * (b' * edgeStrength lam mu b * X * (X ^ 2 - Y ^ 2) / (X ^ 2 + Y ^ 2) ^ 2) := by
  have h1 : 0 < X ^ 2 - Y ^ 2 := sub_pos.2 (sq_lt_sq.2 hXY)
  have hX : X ≠ 0 := abs_pos.1 ((abs_nonneg Y).trans_lt hXY)
  have h2 : 0 < X ^ 2 := by positivity
  have h3 : 0 < X ^ 2 + Y ^ 2 := by positivity
  rw [mul_div_assoc', show X * (b' * edgeStrength lam mu b * X * (X ^ 2 - Y ^ 2))
    = b' * edgeStrength lam mu b * X ^ 2 * (X ^ 2 - Y ^ 2) by ring]
  exact div_pos (mul_pos (mul_pos (edgeStrength_mul_pos hmu h hb) h2) h1) (by positivity)

end PhysicsMath.Elasticity.Dislocations
