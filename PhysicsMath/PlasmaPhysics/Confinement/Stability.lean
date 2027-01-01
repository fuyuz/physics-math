module

public import PhysicsMath.Mathematics.CompactParametricDeriv
public import PhysicsMath.Mathematics.LogConvexGrowth
public import PhysicsMath.Mathematics.ParameterFieldDerivatives
public import PhysicsMath.Mathematics.WeightedFieldNorm
public import PhysicsMath.Mathematics.PathSpeed
public import PhysicsMath.PlasmaPhysics.Confinement.EnergyPrinciple

/-!
# The energy principle

For a motion `ρ ∂²ξ/∂t² = F(ξ)` of small amplitude about a static equilibrium the energy
`½ ∫ ρ |∂ξ/∂t|² + W(ξ)` is constant. If `W ≥ 0` for all displacements, `√(∫ρ|ξ|²)` grows at most
linearly in time: no exponential instability. If `W(ξ₀) < 0`, the motion that starts at `ξ₀` with
the velocity `Γξ₀`, `Γ² = -2W(ξ₀)/∫ρ|ξ₀|²`, grows at least as `e^{Γt}`, and so does (with another
rate, after a time) the motion that starts there at rest.

## Physical assumptions
The linearized equations of ideal magnetohydrodynamics with an adiabatic pressure about a static
equilibrium (`IsLinearMotion`; `Linearization.lean` derives them). The displacement vanishes outside
a fixed compact set: a rigid wall that the disturbance does not reach. The theorems are about
motions that exist; the existence of a solution of the initial value problem is not proved here.

## Main definitions
- `IsLinearMotion ρ γ p B ξ w`
- `displacementNormSq ρ ξ`: `∫ ρ |ξ|²`

## Main results
- `IsLinearMotion.energy_conserved`
- `IsLinearMotion.sqrt_norm_le`: **stability** if `W ≥ 0`
- `IsLinearMotion.exponential_growth`: **instability** if `W(ξ₀) < 0`
- `IsLinearMotion.exponential_growth_of_rest`

## References
- I. B. Bernstein, E. A. Frieman, M. D. Kruskal, R. M. Kulsrud, *An energy principle for
  hydromagnetic stability problems*, Proc. R. Soc. Lond. A **244**, 17 (1958)
- G. Laval, C. Mercier, R. Pellat, *Necessity of the energy principles for magnetostatic stability*,
  Nucl. Fusion **5**, 156 (1965)
-/

@[expose] public section

open Matrix MeasureTheory Metric Real PhysicsMath.Mathematics
open scoped ContDiff

namespace PhysicsMath.PlasmaPhysics

/-- `∫ ρ |ξ|²`, twice the kinetic energy if `ξ` is a velocity. -/
noncomputable def displacementNormSq (ρ : (Fin 3 → ℝ) → ℝ) (ξ : (Fin 3 → ℝ) → Fin 3 → ℝ) : ℝ :=
  ∫ x, ρ x * (ξ x ⬝ᵥ ξ x)

/-- A **motion of small amplitude** about the static equilibrium `(p, B)` of a plasma with the
density `ρ`: the displacement `ξ t` at the time `t` and its velocity `w t` obey `ρ ∂w/∂t = F(ξ)`.
The displacement is twice continuously differentiable and vanishes outside a compact set. -/
structure IsLinearMotion (ρ : (Fin 3 → ℝ) → ℝ) (γ : ℝ) (p : (Fin 3 → ℝ) → ℝ)
    (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (ξ w : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop where
  contDiff_displacement : ContDiff ℝ 2 fun z : ℝ × (Fin 3 → ℝ) => ξ z.1 z.2
  compact_support : ∃ K : Set (Fin 3 → ℝ), IsCompact K ∧ ∀ t, ∀ x ∉ K, ξ t x = 0
  /-- `w = ∂ξ/∂t`. -/
  velocity : ∀ t x, HasDerivAt (fun s => ξ s x) (w t x) t
  /-- `ρ ∂w/∂t = F(ξ)`. -/
  momentum : ∀ t x, HasDerivAt (fun s => ρ x • w s x) (mhdForce γ p B (ξ t) x) t

variable {ρ p : (Fin 3 → ℝ) → ℝ} {γ : ℝ} {B : (Fin 3 → ℝ) → Fin 3 → ℝ}
  {ξ w : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}

namespace IsLinearMotion

variable (h : IsLinearMotion ρ γ p B ξ w)

include h

theorem contDiff_slice (t : ℝ) : ContDiff ℝ 2 (ξ t) :=
  h.contDiff_displacement.comp (contDiff_const.prodMk contDiff_id)

theorem hasCompactSupport_displacement (t : ℝ) : HasCompactSupport (ξ t) := by
  obtain ⟨K, hK, h0⟩ := h.compact_support
  exact HasCompactSupport.intro hK (h0 t)

/-- The velocity is the derivative of `ξ` in the direction of the time. -/
theorem contDiff_velocity : ContDiff ℝ 1 fun z : ℝ × (Fin 3 → ℝ) => w z.1 z.2 := by
  set Ξ := fun z : ℝ × (Fin 3 → ℝ) => ξ z.1 z.2 with hΞ
  have e : (fun z : ℝ × (Fin 3 → ℝ) => w z.1 z.2) = fun z => fderiv ℝ Ξ z (1, 0) := by
    funext z
    have hd : HasDerivAt (fun s => Ξ (s, z.2)) (fderiv ℝ Ξ z (1, 0)) z.1 :=
      ((h.contDiff_displacement.differentiable two_ne_zero z).hasFDerivAt).comp_hasDerivAt
        (f := fun s : ℝ => (s, z.2)) z.1 ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
    exact (h.velocity z.1 z.2).unique hd
  rw [e]
  exact (h.contDiff_displacement.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem contDiff_velocity_slice (t : ℝ) : ContDiff ℝ 1 (w t) :=
  h.contDiff_velocity.comp (contDiff_const.prodMk contDiff_id)

theorem velocity_eq_zero {K : Set (Fin 3 → ℝ)} (h0 : ∀ t, ∀ x ∉ K, ξ t x = 0) (t : ℝ)
    {x : Fin 3 → ℝ} (hx : x ∉ K) : w t x = 0 := by
  have : (fun s => ξ s x) = fun _ => 0 := funext fun s => h0 s x hx
  have hv := h.velocity t x
  rw [this] at hv
  exact hv.unique (hasDerivAt_const t 0)

theorem hasCompactSupport_velocity (t : ℝ) : HasCompactSupport (w t) := by
  obtain ⟨K, hK, h0⟩ := h.compact_support
  exact HasCompactSupport.intro hK fun x hx => h.velocity_eq_zero h0 t hx

/-- The derivative of `∫ ρ |ξ|²`. -/
theorem hasDerivAt_normSq (hρ : ContDiff ℝ 1 ρ) (t : ℝ) :
    HasDerivAt (fun s => displacementNormSq ρ (ξ s)) (2 * ∫ x, ρ x * (ξ t x ⬝ᵥ w t x)) t := by
  obtain ⟨K, hK, h0⟩ := h.compact_support
  have hF : ContDiff ℝ 1 fun z : ℝ × (Fin 3 → ℝ) => ρ z.2 * (ξ z.1 z.2 ⬝ᵥ ξ z.1 z.2) :=
    (hρ.comp contDiff_snd).mul (ContDiff.sum fun i _ =>
      ((contDiff_pi.1 h.contDiff_displacement i).of_le one_le_two).mul
        ((contDiff_pi.1 h.contDiff_displacement i).of_le one_le_two))
  have hd := hasDerivAt_integral_prod (μ := volume) hF hK (t := t) one_pos fun s _ x hx => by
    simp only [h0 s x hx, dotProduct_zero, mul_zero]
  refine hd.congr_deriv ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h1 : HasDerivAt (fun s => ρ x * (ξ s x ⬝ᵥ ξ s x)) (2 * (ρ x * (ξ t x ⬝ᵥ w t x))) t :=
    ((HasDerivAt.dotProduct_fin (h.velocity t x) (h.velocity t x)).const_mul (ρ x)).congr_deriv
      (by rw [dotProduct_comm (w t x)]; ring)
  exact (((hF.differentiable one_ne_zero (t, x)).hasFDerivAt).comp_hasDerivAt
    (f := fun s : ℝ => (s, x)) t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).unique h1

private theorem hasDerivAt_integral_rho (hρ : ContDiff ℝ 1 ρ) (hp : ContDiff ℝ 2 p)
    (hB : ContDiff ℝ 2 B) {u : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hu : ContDiff ℝ 1 fun z : ℝ × (Fin 3 → ℝ) => u z.1 z.2)
    {u' : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ} (hu' : ∀ t x, HasDerivAt (fun s => u s x) (u' t x) t)
    (t : ℝ) :
    HasDerivAt (fun s => ∫ x, ρ x * (u s x ⬝ᵥ w s x))
      ((∫ x, ρ x * (u' t x ⬝ᵥ w t x)) + ∫ x, u t x ⬝ᵥ mhdForce γ p B (ξ t) x) t := by
  obtain ⟨K, hK, h0⟩ := h.compact_support
  have hw := h.contDiff_velocity
  have hF : ContDiff ℝ 1 fun z : ℝ × (Fin 3 → ℝ) => ρ z.2 * (u z.1 z.2 ⬝ᵥ w z.1 z.2) :=
    (hρ.comp contDiff_snd).mul (ContDiff.sum fun i _ =>
      (contDiff_pi.1 hu i).mul (contDiff_pi.1 hw i))
  have hd := hasDerivAt_integral_prod (μ := volume) hF hK (t := t) one_pos fun s _ x hx => by
    simp only [h.velocity_eq_zero h0 s hx, dotProduct_zero, mul_zero]
  have huc : ∀ {v : (Fin 3 → ℝ) → Fin 3 → ℝ}, Continuous v →
      Integrable fun x => ρ x * (v x ⬝ᵥ w t x) := by
    intro v hv
    refine (hρ.continuous.mul (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hv).mul ((continuous_apply i).comp
        (h.contDiff_velocity_slice t).continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun x hx => ?_)
    show ρ x * (v x ⬝ᵥ w t x) = 0
    rw [h.velocity_eq_zero h0 t hx, dotProduct_zero, mul_zero]
  have hu'c : Continuous (u' t) := by
    set U := fun z : ℝ × (Fin 3 → ℝ) => u z.1 z.2 with hU
    have e : u' t = fun x => fderiv ℝ U (t, x) (1, 0) := by
      funext x
      exact (hu' t x).unique (((hu.differentiable one_ne_zero (t, x)).hasFDerivAt).comp_hasDerivAt
        (f := fun s : ℝ => (s, x)) t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)))
    rw [e]
    exact ((hu.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have hut : Continuous (u t) := hu.continuous.comp (continuous_const.prodMk continuous_id)
  have hFc := continuous_mhdForce (γ := γ) hp hB (h.contDiff_slice t)
  have i2 : Integrable fun x => u t x ⬝ᵥ mhdForce γ p B (ξ t) x := by
    refine (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hut).mul
      ((continuous_apply i).comp hFc)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun x hx => ?_)
    have hm := h.momentum t x
    have hz : (fun s => ρ x • w s x) = fun _ => 0 :=
      funext fun s => by rw [h.velocity_eq_zero h0 s hx, smul_zero]
    rw [hz] at hm
    show u t x ⬝ᵥ mhdForce γ p B (ξ t) x = 0
    rw [hm.unique (hasDerivAt_const t 0), dotProduct_zero]
  refine hd.congr_deriv ?_
  rw [← integral_add (huc hu'c) i2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h1 : HasDerivAt (fun s => ρ x * (u s x ⬝ᵥ w s x))
      (ρ x * (u' t x ⬝ᵥ w t x) + u t x ⬝ᵥ mhdForce γ p B (ξ t) x) t := by
    have e : (fun s => ρ x * (u s x ⬝ᵥ w s x)) = fun s => u s x ⬝ᵥ (ρ x • w s x) := by
      funext s
      rw [dotProduct_smul, smul_eq_mul]
    rw [e]
    refine (HasDerivAt.dotProduct_fin (hu' t x) (h.momentum t x)).congr_deriv ?_
    rw [dotProduct_smul, smul_eq_mul]
  exact (((hF.differentiable one_ne_zero (t, x)).hasFDerivAt).comp_hasDerivAt
    (f := fun s : ℝ => (s, x)) t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).unique h1

/-- The derivative of the energy form of the displacement. -/
private theorem hasDerivAt_energyForm (he : IsStaticEquilibrium p B) (hp : ContDiff ℝ 2 p)
    (hB : ContDiff ℝ 2 B) (t : ℝ) :
    HasDerivAt (fun s => energyForm γ p B (ξ s) (ξ s)) (2 * energyForm γ p B (ξ t) (w t)) t := by
  obtain ⟨K, hK, h0⟩ := h.compact_support
  have hξ := h.contDiff_displacement
  have hB' : ContDiff ℝ 2 fun z : ℝ × (Fin 3 → ℝ) => B z.2 := hB.comp contDiff_snd
  have hcross : ContDiff ℝ 2 fun z : ℝ × (Fin 3 → ℝ) => ξ z.1 z.2 ⨯₃ B z.2 := by
    have h1 := contDiff_pi.1 hξ
    have h2 := contDiff_pi.1 hB'
    refine contDiff_pi.2 fun i => ?_
    fin_cases i <;> simp only [cross_apply, Fin.reduceFinMk, Matrix.cons_val] <;>
      exact ((h1 _).mul (h2 _)).sub ((h1 _).mul (h2 _))
  -- the parts of the density, jointly in time and space
  have hQ : ContDiff ℝ 1 fun z : ℝ × (Fin 3 → ℝ) => perturbedField B (ξ z.1) z.2 :=
    contDiff_slice_curl (G := fun s x => ξ s x ⨯₃ B x) hcross
  have hD : ContDiff ℝ 1 fun z : ℝ × (Fin 3 → ℝ) => vecDiv (ξ z.1) z.2 :=
    ContDiff.sum fun i _ => contDiff_slice_partialDeriv (G := fun z => ξ z.1 z.2 i)
      (contDiff_pi.1 hξ i) i
  have hξ1 : ContDiff ℝ 1 fun z : ℝ × (Fin 3 → ℝ) => ξ z.1 z.2 := hξ.of_le one_le_two
  have hg : ContDiff ℝ 1 fun z : ℝ × (Fin 3 → ℝ) => vecGrad p z.2 :=
    (contDiff_vecGrad (n := 1) hp).comp contDiff_snd
  have hj : ContDiff ℝ 1 fun z : ℝ × (Fin 3 → ℝ) => vecCurl B z.2 :=
    (contDiff_vecCurl (n := 1) hB).comp contDiff_snd
  have hp1 : ContDiff ℝ 1 fun z : ℝ × (Fin 3 → ℝ) => p z.2 :=
    (hp.of_le one_le_two).comp contDiff_snd
  have hdot : ∀ {a b : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ}, ContDiff ℝ 1 a → ContDiff ℝ 1 b →
      ContDiff ℝ 1 fun z => a z ⬝ᵥ b z := fun ha hb =>
    ContDiff.sum fun i _ => (contDiff_pi.1 ha i).mul (contDiff_pi.1 hb i)
  have hjx : ContDiff ℝ 1 fun z : ℝ × (Fin 3 → ℝ) => vecCurl B z.2 ⨯₃ ξ z.1 z.2 := by
    have h1 := contDiff_pi.1 hj
    have h2 := contDiff_pi.1 hξ1
    refine contDiff_pi.2 fun i => ?_
    fin_cases i <;> simp only [cross_apply, Fin.reduceFinMk, Matrix.cons_val] <;>
      exact ((h1 _).mul (h2 _)).sub ((h1 _).mul (h2 _))
  have hF : ContDiff ℝ 1 fun z : ℝ × (Fin 3 → ℝ) =>
      energyDensity γ p B (ξ z.1) (ξ z.1) z.2 :=
    (((hdot hQ hQ).add ((contDiff_const.mul hp1).mul (hD.mul hD))).add
      ((hdot hξ1 hg).mul hD)).add (hdot hQ hjx)
  have hd := hasDerivAt_integral_prod (μ := volume) hF hK (t := t) one_pos fun s _ x hx => by
    have hx' : x ∉ tsupport (ξ s) := fun hc =>
      hx (closure_minimal (fun y hy => by_contra fun hyK => Function.mem_support.1 hy (h0 s y hyK))
        hK.isClosed hc)
    simp only [energyDensity, perturbedField_eq_zero_of_notMem_tsupport hx',
      vecDiv_eq_zero_of_notMem_tsupport hx', h0 s x hx, zero_dotProduct, mul_zero,
      add_zero]
  refine hd.congr_deriv ?_
  -- the derivative of the density at a point
  have key : ∀ x, fderiv ℝ (fun z : ℝ × (Fin 3 → ℝ) => energyDensity γ p B (ξ z.1) (ξ z.1) z.2)
      (t, x) (1, 0)
      = energyDensity γ p B (w t) (ξ t) x + energyDensity γ p B (ξ t) (w t) x := by
    intro x
    have hQt : HasDerivAt (fun s => perturbedField B (ξ s) x) (perturbedField B (w t) x) t :=
      hasDerivAt_slice_curl (G := fun s x => ξ s x ⨯₃ B x) hcross
        (g := fun x => w t x ⨯₃ B x) (fun y => by
          have h1 := hasDerivAt_pi.1 (h.velocity t y)
          refine hasDerivAt_pi.2 fun i => ?_
          fin_cases i <;> simp only [cross_apply, Fin.reduceFinMk, Matrix.cons_val] <;>
            exact ((h1 _).mul_const _).sub ((h1 _).mul_const _)) x
    have hDt : HasDerivAt (fun s => vecDiv (ξ s) x) (vecDiv (w t) x) t :=
      HasDerivAt.fun_sum fun i _ => hasDerivAt_slice_partialDeriv
        (G := fun z => ξ z.1 z.2 i) (contDiff_pi.1 hξ i)
        (fun y => hasDerivAt_pi.1 (h.velocity t y) i) i x
    have hjt : HasDerivAt (fun s => vecCurl B x ⨯₃ ξ s x) (vecCurl B x ⨯₃ w t x) t := by
      have h1 := hasDerivAt_pi.1 (h.velocity t x)
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i <;> simp only [cross_apply, Fin.reduceFinMk, Matrix.cons_val] <;>
        exact ((h1 _).const_mul _).sub ((h1 _).const_mul _)
    have hgt : HasDerivAt (fun s => ξ s x ⬝ᵥ vecGrad p x) (w t x ⬝ᵥ vecGrad p x) t :=
      (HasDerivAt.dotProduct_fin (h.velocity t x) (hasDerivAt_const t _)).congr_deriv
        (by rw [dotProduct_zero, add_zero])
    have h1 : HasDerivAt (fun s => energyDensity γ p B (ξ s) (ξ s) x)
        (energyDensity γ p B (w t) (ξ t) x + energyDensity γ p B (ξ t) (w t) x) t := by
      refine ((((HasDerivAt.dotProduct_fin hQt hQt).add ((hDt.mul hDt).const_mul (γ * p x))).add
        (hgt.mul hDt)).add (HasDerivAt.dotProduct_fin hQt hjt)).congr_deriv ?_
      simp only [energyDensity]
      ring
    exact (((hF.differentiable one_ne_zero (t, x)).hasFDerivAt).comp_hasDerivAt
      (f := fun s : ℝ => (s, x)) t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).unique h1
  have hp' : ContDiff ℝ 1 p := hp.of_le one_le_two
  have hξt : ContDiff ℝ 1 (ξ t) := (h.contDiff_slice t).of_le one_le_two
  have hwt := h.contDiff_velocity_slice t
  simp only [key]
  rw [integral_add (integrable_energyDensity hp' hB hwt hξt (h.hasCompactSupport_velocity t))
    (integrable_energyDensity hp' hB hξt hwt (h.hasCompactSupport_displacement t)), two_mul]
  exact congrArg (· + energyForm γ p B (ξ t) (w t)) (energyForm_comm he hp hB hwt hξt
    (h.hasCompactSupport_velocity t) (h.hasCompactSupport_displacement t))

/-- The derivative of `J = 2 ∫ ρ ξ·w` is `2K - 2U`. -/
private theorem hasDerivAt_cross (hρ : ContDiff ℝ 1 ρ) (hp : ContDiff ℝ 2 p)
    (hB : ContDiff ℝ 2 B) (t : ℝ) :
    HasDerivAt (fun s => 2 * ∫ x, ρ x * (ξ s x ⬝ᵥ w s x))
      (2 * displacementNormSq ρ (w t) - 2 * energyForm γ p B (ξ t) (ξ t)) t := by
  have hd := (h.hasDerivAt_integral_rho hρ hp hB
    (h.contDiff_displacement.of_le one_le_two) h.velocity t).const_mul 2
  rw [integral_dotProduct_mhdForce hp hB (h.contDiff_slice t)
    ((h.contDiff_slice t).of_le one_le_two) (h.hasCompactSupport_displacement t)] at hd
  refine hd.congr_deriv ?_
  rw [displacementNormSq]
  ring

/-- **Conservation of energy**: `∫ ρ |∂ξ/∂t|² + 2W(ξ)` is constant. -/
theorem energy_conserved (he : IsStaticEquilibrium p B) (hp : ContDiff ℝ 2 p)
    (hB : ContDiff ℝ 2 B) (hρ : ContDiff ℝ 1 ρ) (s t : ℝ) :
    displacementNormSq ρ (w t) + energyForm γ p B (ξ t) (ξ t)
      = displacementNormSq ρ (w s) + energyForm γ p B (ξ s) (ξ s) := by
  have hder : ∀ r, HasDerivAt
      (fun r => displacementNormSq ρ (w r) + energyForm γ p B (ξ r) (ξ r)) 0 r := by
    intro r
    -- `∂w/∂t` exists where the density does not vanish
    have hK : HasDerivAt (fun r => displacementNormSq ρ (w r))
        (-(2 * energyForm γ p B (ξ r) (w r))) r := by
      obtain ⟨K, hK, h0⟩ := h.compact_support
      have hw := h.contDiff_velocity
      have hF : ContDiff ℝ 1 fun z : ℝ × (Fin 3 → ℝ) => ρ z.2 * (w z.1 z.2 ⬝ᵥ w z.1 z.2) :=
        (hρ.comp contDiff_snd).mul (ContDiff.sum fun i _ =>
          (contDiff_pi.1 hw i).mul (contDiff_pi.1 hw i))
      have hd := hasDerivAt_integral_prod (μ := volume) hF hK (t := r) one_pos fun s _ x hx => by
        simp only [h.velocity_eq_zero h0 s hx, dotProduct_zero, mul_zero]
      have hwr := h.contDiff_velocity_slice r
      refine hd.congr_deriv ?_
      rw [show -(2 * energyForm γ p B (ξ r) (w r))
        = ∫ x, 2 * (w r x ⬝ᵥ mhdForce γ p B (ξ r) x) by
          rw [integral_const_mul, integral_dotProduct_mhdForce hp hB (h.contDiff_slice r) hwr
            (h.hasCompactSupport_velocity r), mul_neg]]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have hF1 := ((hF.differentiable one_ne_zero (r, x)).hasFDerivAt).comp_hasDerivAt
        (f := fun s : ℝ => (s, x)) r ((hasDerivAt_id r).prodMk (hasDerivAt_const r x))
      have hwx : DifferentiableAt ℝ (fun s => w s x) r :=
        (hw.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero r
      have hm : ρ x • deriv (fun s => w s x) r = mhdForce γ p B (ξ r) x :=
        (hwx.hasDerivAt.const_smul (ρ x)).unique (h.momentum r x)
      have h1 : HasDerivAt (fun s => ρ x * (w s x ⬝ᵥ w s x))
          (2 * (w r x ⬝ᵥ mhdForce γ p B (ξ r) x)) r := by
        refine ((HasDerivAt.dotProduct_fin hwx.hasDerivAt
          hwx.hasDerivAt).const_mul (ρ x)).congr_deriv ?_
        rw [← hm, dotProduct_smul, smul_eq_mul, dotProduct_comm (deriv _ _)]
        ring
      exact hF1.unique h1
    refine (hK.add (h.hasDerivAt_energyForm he hp hB r)).congr_deriv ?_
    ring
  exact is_const_of_deriv_eq_zero (fun r => (hder r).differentiableAt) (fun r => (hder r).deriv)
    t s

end IsLinearMotion

namespace IsLinearMotion

variable (h : IsLinearMotion ρ γ p B ξ w)

include h

/-- **Stability**: if the energy of every displacement is nonnegative, `√(∫ρ|ξ|²)` grows at most
linearly, so no motion grows exponentially. -/
theorem sqrt_norm_le (he : IsStaticEquilibrium p B) (hp : ContDiff ℝ 2 p)
    (hB : ContDiff ℝ 2 B) (hρc : ContDiff ℝ 1 ρ) (hρ : ∀ x, 0 < ρ x)
    (hW : ∀ η : (Fin 3 → ℝ) → Fin 3 → ℝ, ContDiff ℝ 2 η → HasCompactSupport η →
      0 ≤ potentialEnergy γ p B η) {t : ℝ} (ht : 0 ≤ t) :
    √(displacementNormSq ρ (ξ t)) ≤ √(displacementNormSq ρ (ξ 0))
      + √(displacementNormSq ρ (w 0) + energyForm γ p B (ξ 0) (ξ 0)) * t := by
  refine sqrt_le_of_nonneg_potential (I := fun s => displacementNormSq ρ (ξ s))
    (K := fun s => displacementNormSq ρ (w s)) (U := fun s => energyForm γ p B (ξ s) (ξ s))
    (h.hasDerivAt_normSq hρc) (fun s => integral_weight_dotProduct_self_nonneg hρ _)
    (fun s => integral_weight_dotProduct_self_nonneg hρ _)
    (fun s => ?_) (fun s => h.energy_conserved he hp hB hρc 0 s) (fun s => ?_) ht
  · have := hW _ (h.contDiff_slice s) (h.hasCompactSupport_displacement s)
    unfold potentialEnergy at this
    linarith
  · exact sq_two_mul_integral_weight_le hρc.continuous hρ (h.contDiff_slice s).continuous
      (h.contDiff_velocity_slice s).continuous (h.hasCompactSupport_displacement s)
      (h.hasCompactSupport_velocity s)

/-- **Instability**: if `W(ξ 0) < 0` and the motion starts with the velocity `Γ ξ 0`, where
`Γ² ∫ρ|ξ 0|² = -2 W(ξ 0)`, then `∫ρ|ξ|²` grows at least as `e^{2Γt}`. -/
theorem exponential_growth (he : IsStaticEquilibrium p B) (hp : ContDiff ℝ 2 p)
    (hB : ContDiff ℝ 2 B) (hρc : ContDiff ℝ 1 ρ) (hρ : ∀ x, 0 < ρ x)
    (hW : potentialEnergy γ p B (ξ 0) < 0) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (hΓW : Γ ^ 2 * displacementNormSq ρ (ξ 0) = -(2 * potentialEnergy γ p B (ξ 0)))
    (hw : w 0 = Γ • ξ 0) {t : ℝ} (ht : 0 ≤ t) :
    0 < displacementNormSq ρ (ξ 0) ∧
      displacementNormSq ρ (ξ 0) * exp (2 * Γ * t) ≤ displacementNormSq ρ (ξ t) := by
  have hne : ξ 0 ≠ 0 := by
    intro h0
    refine hW.ne ?_
    have hz : ∀ x, energyDensity γ p B (ξ 0) (ξ 0) x = 0 := fun x => by
      have hx : x ∉ tsupport (ξ 0) := by simp [h0]
      have hx0 : ξ 0 x = 0 := by rw [h0, Pi.zero_apply]
      simp only [energyDensity, perturbedField_eq_zero_of_notMem_tsupport hx,
        vecDiv_eq_zero_of_notMem_tsupport hx, hx0, zero_dotProduct, mul_zero, add_zero]
    simp only [potentialEnergy, energyForm, hz, integral_zero, zero_div]
  have hpos := integral_weight_dotProduct_self_pos hρc.continuous hρ (h.contDiff_slice 0).continuous
    (h.hasCompactSupport_displacement 0) hne
  have hK0 : displacementNormSq ρ (w 0) = Γ ^ 2 * displacementNormSq ρ (ξ 0) := by
    unfold displacementNormSq
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hw, Pi.smul_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hJ0 : (2 * ∫ x, ρ x * (ξ 0 x ⬝ᵥ w 0 x)) = 2 * Γ * displacementNormSq ρ (ξ 0) := by
    unfold displacementNormSq
    rw [mul_assoc, ← integral_const_mul Γ]
    refine congrArg _ (integral_congr_ae (ae_of_all _ fun x => ?_))
    simp only [hw, Pi.smul_apply, dotProduct_smul, smul_eq_mul]
    ring
  have hE : displacementNormSq ρ (w 0) + energyForm γ p B (ξ 0) (ξ 0) = 0 := by
    rw [hK0, hΓW, potentialEnergy]
    ring
  refine ⟨hpos, ?_⟩
  have := mul_exp_le_of_nonpos_energy (I := fun s => displacementNormSq ρ (ξ s))
    (J := fun s => 2 * ∫ x, ρ x * (ξ s x ⬝ᵥ w s x))
    (K := fun s => displacementNormSq ρ (w s)) (U := fun s => energyForm γ p B (ξ s) (ξ s))
    (h.hasDerivAt_normSq hρc) (h.hasDerivAt_cross hρc hp hB)
    (fun s => integral_weight_dotProduct_self_nonneg hρ _)
    (fun s => h.energy_conserved he hp hB hρc 0 s) hE.le
    (fun s => sq_two_mul_integral_weight_le hρc.continuous hρ (h.contDiff_slice s).continuous
      (h.contDiff_velocity_slice s).continuous (h.hasCompactSupport_displacement s)
      (h.hasCompactSupport_velocity s)) hΓ hpos hJ0.ge ht
  simpa only [sub_zero] using this

/-- **Instability from rest**: if `W(ξ 0) < 0` and the motion starts at rest, then `∫ρ|ξ|²` grows
at least exponentially from the time `1` on. -/
theorem exponential_growth_of_rest (he : IsStaticEquilibrium p B) (hp : ContDiff ℝ 2 p)
    (hB : ContDiff ℝ 2 B) (hρc : ContDiff ℝ 1 ρ) (hρ : ∀ x, 0 < ρ x)
    (hW : potentialEnergy γ p B (ξ 0) < 0) (hw : w 0 = 0) :
    ∃ Γ c : ℝ, 0 < Γ ∧ 0 < c ∧
      ∀ t, 1 ≤ t → c * exp (2 * Γ * t) ≤ displacementNormSq ρ (ξ t) := by
  set I := fun s => displacementNormSq ρ (ξ s) with hI
  set J := fun s => 2 * ∫ x, ρ x * (ξ s x ⬝ᵥ w s x) with hJ
  have hE : ∀ s, displacementNormSq ρ (w s) + energyForm γ p B (ξ s) (ξ s)
      = energyForm γ p B (ξ 0) (ξ 0) := by
    intro s
    rw [h.energy_conserved he hp hB hρc 0 s]
    have : displacementNormSq ρ (w 0) = 0 := by
      simp only [displacementNormSq, hw, Pi.zero_apply, dotProduct_zero, mul_zero, integral_zero]
    rw [this, zero_add]
  have hE0 : energyForm γ p B (ξ 0) (ξ 0) < 0 := by
    unfold potentialEnergy at hW
    linarith
  have hJ0 : J 0 = 0 := by
    simp only [hJ, hw, Pi.zero_apply, dotProduct_zero, mul_zero, integral_zero]
  have hrest := add_mul_sq_le_of_nonpos_energy (I := I) (J := J)
    (K := fun s => displacementNormSq ρ (w s)) (U := fun s => energyForm γ p B (ξ s) (ξ s))
    (h.hasDerivAt_normSq hρc) (h.hasDerivAt_cross hρc hp hB)
    (fun s => integral_weight_dotProduct_self_nonneg hρ _)
    hE hJ0.ge (t := 1) zero_le_one
  have hI1 : 0 < I 1 := by
    have h1 := hrest.1
    have h2 : 0 ≤ I 0 := integral_weight_dotProduct_self_nonneg hρ _
    linear_combination h1 + h2 + hE0
  have hJ1 : 0 < J 1 := by
    have h1 := hrest.2
    linear_combination h1 + 2 * hE0
  set Γ := J 1 / (2 * I 1) with hΓ
  have hΓ0 : 0 < Γ := div_pos hJ1 (mul_pos two_pos hI1)
  refine ⟨Γ, I 1 * exp (-(2 * Γ)), hΓ0, mul_pos hI1 (exp_pos _), fun t ht => ?_⟩
  have := mul_exp_le_of_nonpos_energy (I := I) (J := J)
    (K := fun s => displacementNormSq ρ (w s)) (U := fun s => energyForm γ p B (ξ s) (ξ s))
    (h.hasDerivAt_normSq hρc) (h.hasDerivAt_cross hρc hp hB)
    (fun s => integral_weight_dotProduct_self_nonneg hρ _)
    hE hE0.le (fun s => sq_two_mul_integral_weight_le hρc.continuous hρ
      (h.contDiff_slice s).continuous
      (h.contDiff_velocity_slice s).continuous (h.hasCompactSupport_displacement s)
      (h.hasCompactSupport_velocity s)) hΓ0.le hI1
    (le_of_eq (show 2 * Γ * I 1 = J 1 by
      have := hI1.ne'
      rw [hΓ]
      field_simp)) ht
  refine le_trans (le_of_eq ?_) this
  rw [mul_assoc, ← exp_add]
  ring_nf

end IsLinearMotion

end PhysicsMath.PlasmaPhysics
