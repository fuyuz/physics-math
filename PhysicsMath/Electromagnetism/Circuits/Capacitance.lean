module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import PhysicsMath.Electromagnetism.Electrostatics.Uniqueness
public import PhysicsMath.Mathematics.NewtonPotential
public import PhysicsMath.Mathematics.SphereShell

/-!
# Conductors and capacitance

Charges on conductors `K_a` are in equilibrium if their potential is constant on each of them.
Green's reciprocity `∑ V_a q'_a = ∑ V'_a q_a` holds for any two equilibria. It gives the
**capacitance matrix**: with the equilibria in which one conductor has the potential `1` and the
others `0`, every equilibrium has `q = C V`, and `C` is symmetric. A ball has `C = 4πR`, two
concentric spheres `4π ab/(b - a)`, parallel plates `1/d` per area.

## Physical assumptions
- **Electrostatics** in vacuum (Heaviside–Lorentz units): the potential of a charge distribution
  is `∫ dq/(4π|x - y|)`.
- **Conductors** are sets on which the potential is constant; their surface charges are a measure
  `μ` with a density `f`. That this is the equilibrium of a conductor is an input.
- For the plates the potential depends on one coordinate only (the plates are infinite, the
  fields at the rim are neglected).

## Main definitions
- `IsEquilibriumCharge K V μ f`, `conductorCharge K μ f`

## Main results
- `reciprocity`, `conductorCharge_eq_sum`, `capacitance_symm`
- `isEquilibriumCharge_ball`, `conductorCharge_ball`
- `spherical_capacitor`, `plate_capacitor`

The coaxial cable, with the capacitance `2π/ln(b/a)` per length, is in
`GuidedWaves/Coax.lean`.

## Not covered
Existence of the equilibrium for general conductors, positive definiteness of `C` and the sign of
its off-diagonal entries.

## References
- G. Green, *An essay on the application of mathematical analysis to the theories of electricity
  and magnetism* (1828)
- J. D. Jackson, *Classical Electrodynamics*, §1.11
-/

@[expose] public section

open MeasureTheory Set Metric PhysicsMath.Mathematics
open PhysicsMath.Electromagnetism.Electrostatics
open scoped Real Topology

namespace PhysicsMath.Electromagnetism.Circuits

variable {m : ℕ} {K : Fin m → Set Space} {V V' : Fin m → ℝ} {μ μ' : Measure Space}
  {f f' : Space → ℝ}

/-- **Charges in equilibrium** on the conductors `K`: the charge `f dμ` sits on them, and its
potential is `V a` everywhere on the conductor `a`. -/
structure IsEquilibriumCharge (K : Fin m → Set Space) (V : Fin m → ℝ) (μ : Measure Space)
    (f : Space → ℝ) : Prop where
  /-- There is no charge outside the conductors. -/
  supported : μ (⋃ a, K a)ᶜ = 0
  integrable : Integrable f μ
  /-- The potential is an honest integral. -/
  integrable_potential : ∀ x, Integrable (fun y => newtonKernel (x - y) * f y) μ
  potential : ∀ a, ∀ x ∈ K a, ∫ y, newtonKernel (x - y) * f y ∂μ = V a

/-- The charge of the conductor `a`. -/
noncomputable def conductorCharge (K : Fin m → Set Space) (μ : Measure Space) (f : Space → ℝ)
    (a : Fin m) : ℝ :=
  ∫ y in K a, f y ∂μ

/-- The integral of the potential of one equilibrium against the charges of another one. -/
private theorem integral_potential_mul (hK : ∀ a, MeasurableSet (K a))
    (hd : Pairwise fun a b => Disjoint (K a) (K b)) (h : IsEquilibriumCharge K V μ f)
    (h' : IsEquilibriumCharge K V' μ' f')
    (hi : Integrable (fun x => (∫ y, newtonKernel (x - y) * f' y ∂μ') * f x) μ) :
    ∫ x, (∫ y, newtonKernel (x - y) * f' y ∂μ') * f x ∂μ
      = ∑ a, V' a * conductorCharge K μ f a := by
  have hae : ∀ᵐ x ∂μ, x ∈ ⋃ a, K a := by
    rw [ae_iff]
    exact h.supported
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := ⋃ a, K a)
    (by filter_upwards [hae] with x hx hn using (hn hx).elim),
    integral_iUnion_fintype hK hd fun a => hi.integrableOn]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [conductorCharge, ← integral_const_mul]
  refine setIntegral_congr_fun (hK a) fun x hx => ?_
  rw [h'.potential a x hx]

/-- **Green's reciprocity**: `∑ V_a q'_a = ∑ V'_a q_a`. -/
theorem reciprocity [SFinite μ] [SFinite μ'] (hK : ∀ a, MeasurableSet (K a))
    (hd : Pairwise fun a b => Disjoint (K a) (K b)) (h : IsEquilibriumCharge K V μ f)
    (h' : IsEquilibriumCharge K V' μ' f')
    (hi : Integrable (fun p : Space × Space => newtonKernel (p.1 - p.2) * f p.1 * f' p.2)
      (μ.prod μ')) :
    ∑ a, V a * conductorCharge K μ' f' a = ∑ a, V' a * conductorCharge K μ f a := by
  have hsym : ∀ x y : Space, newtonKernel (x - y) = newtonKernel (y - x) := fun x y => by
    rw [newtonKernel, newtonKernel, radius_sub_comm]
  have e1 : ∀ x, ∫ y, newtonKernel (x - y) * f x * f' y ∂μ'
      = (∫ y, newtonKernel (x - y) * f' y ∂μ') * f x := fun x => by
    rw [← integral_mul_const]
    congr 1
    funext y
    ring
  have e2 : ∀ y, ∫ x, newtonKernel (x - y) * f x * f' y ∂μ
      = (∫ x, newtonKernel (y - x) * f x ∂μ) * f' y := fun y => by
    rw [← integral_mul_const]
    congr 1
    funext x
    rw [hsym]
  have h1 := integral_potential_mul hK hd h h'
    (hi.integral_prod_left.congr (ae_of_all _ e1))
  have h2 := integral_potential_mul hK hd h' h
    (hi.integral_prod_right.congr (ae_of_all _ e2))
  rw [← h1, ← h2]
  simp only [← e1, ← e2]
  exact (integral_integral_swap hi).symm

/-- The hypothesis of finite interaction energy for two equilibria. -/
private abbrev FiniteInteraction (μ μ' : Measure Space) (f f' : Space → ℝ) : Prop :=
  Integrable (fun p : Space × Space => newtonKernel (p.1 - p.2) * f p.1 * f' p.2) (μ.prod μ')

/-- **The charges are a linear function of the potentials**, `q_b = ∑_a V_a C_ab`, where `C_ab`
is the charge on `a` in the equilibrium `(σ b, g b)` with the potential `1` on `b` and `0` on the
other conductors. -/
theorem conductorCharge_eq_sum [SFinite μ] (hK : ∀ a, MeasurableSet (K a))
    (hd : Pairwise fun a b => Disjoint (K a) (K b)) (h : IsEquilibriumCharge K V μ f)
    {σ : Fin m → Measure Space} [∀ b, SFinite (σ b)] {g : Fin m → Space → ℝ}
    (hu : ∀ b, IsEquilibriumCharge K (Pi.single b 1) (σ b) (g b))
    (hi : ∀ b, Integrable (fun p : Space × Space =>
      newtonKernel (p.1 - p.2) * f p.1 * g b p.2) (μ.prod (σ b))) (b : Fin m) :
    conductorCharge K μ f b = ∑ a, V a * conductorCharge K (σ b) (g b) a := by
  have h1 := reciprocity hK hd h (hu b) (hi b)
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h1
  exact h1.symm

/-- **The capacitance matrix is symmetric.** -/
theorem capacitance_symm (hK : ∀ a, MeasurableSet (K a))
    (hd : Pairwise fun a b => Disjoint (K a) (K b))
    {σ : Fin m → Measure Space} [∀ b, SFinite (σ b)] {g : Fin m → Space → ℝ}
    (hu : ∀ b, IsEquilibriumCharge K (Pi.single b 1) (σ b) (g b)) (a b : Fin m)
    (hi : Integrable (fun p : Space × Space =>
      newtonKernel (p.1 - p.2) * g a p.1 * g b p.2) ((σ a).prod (σ b))) :
    conductorCharge K (σ b) (g b) a = conductorCharge K (σ a) (g a) b := by
  have h1 := reciprocity hK hd (hu a) (hu b) hi
  simpa [Pi.single_apply, ite_mul] using h1

/-! ### The ball -/

/-- The uniform measure on the sphere of radius `R`, with the total mass `4π`. -/
noncomputable def shellMeasure (R : ℝ) : Measure Space :=
  (sphereMeasure 3).map fun n => R • n

private theorem integral_shellMeasure_newtonKernel {R : ℝ} (hR : 0 < R) (x : Space) :
    Integrable (fun y => newtonKernel (x - y)) (shellMeasure R) ∧
      ∫ y, newtonKernel (x - y) ∂shellMeasure R = (max (radius x) R)⁻¹ := by
  have hm : Measurable fun n : Space => R • n := measurable_const_smul R
  have hk : Measurable fun y : Space => newtonKernel (x - y) := by
    unfold newtonKernel
    exact measurable_const.div (measurable_const.mul
      (continuous_radius.measurable.comp (measurable_const.sub measurable_id)))
  have e : (fun n => newtonKernel (x - R • n))
      = fun n => (4 * π)⁻¹ * (radius (x - R • n))⁻¹ := by
    funext n
    rw [newtonKernel, one_div, mul_inv]
  obtain ⟨hi, hv⟩ := integral_inv_radius_sub_sphere hR x
  refine ⟨?_, ?_⟩
  · rw [shellMeasure, integrable_map_measure hk.aestronglyMeasurable hm.aemeasurable]
    change Integrable (fun n => newtonKernel (x - R • n)) (sphereMeasure 3)
    rw [e]
    exact hi.const_mul _
  · rw [shellMeasure, integral_map hm.aemeasurable hk.aestronglyMeasurable, e,
      integral_const_mul, hv]
    have := Real.pi_ne_zero
    field_simp

private instance (R : ℝ) : IsFiniteMeasure (shellMeasure R) := by
  have : IsFiniteMeasure (sphereMeasure 3) :=
    ⟨by rw [sphereMeasure_three_univ]; exact ENNReal.ofReal_lt_top⟩
  unfold shellMeasure
  infer_instance

private theorem ae_shellMeasure {R : ℝ} (hR : 0 < R) :
    ∀ᵐ y ∂shellMeasure R, radius y ≤ R := by
  have hm : Measurable fun n : Space => R • n := measurable_const_smul R
  have hc : MeasurableSet {y : Space | radius y ≤ R} :=
    (isClosed_le continuous_radius continuous_const).measurableSet
  have h2 : ∀ᵐ n ∂sphereMeasure 3, radius (R • n) ≤ R := by
    have hc' : MeasurableSet {n : Space | radius (R • n) ≤ R} := hm hc
    rw [sphereMeasure, ae_map_iff measurable_ofLp_sphere.aemeasurable hc']
    refine ae_of_all _ fun n => ?_
    have h1 := EuclideanSpace.real_norm_sq_eq (n : EuclideanSpace ℝ (Fin 3))
    rw [norm_eq_of_mem_sphere n, one_pow] at h1
    have h3 : radiusSq (R • WithLp.ofLp (n : EuclideanSpace ℝ (Fin 3))) = R ^ 2 := by
      simp only [radiusSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← h1, mul_one]
    rw [radius, h3, Real.sqrt_sq hR.le]
  rw [shellMeasure]
  exact (ae_map_iff hm.aemeasurable hc).2 h2

/-- **The conducting ball** of radius `R` at the potential `V`: the charge `V R` per unit solid
angle of its surface. -/
theorem isEquilibriumCharge_ball {R : ℝ} (hR : 0 < R) (V : ℝ) :
    IsEquilibriumCharge (fun _ : Fin 1 => {y : Space | radius y ≤ R}) (fun _ => V)
      (shellMeasure R) fun _ => V * R := by
  refine ⟨?_, integrable_const _, fun x => ?_, fun _ x hx => ?_⟩
  · rw [iUnion_const]
    exact ae_shellMeasure hR
  · exact (integral_shellMeasure_newtonKernel hR x).1.mul_const _
  · rw [integral_mul_const, (integral_shellMeasure_newtonKernel hR x).2,
      max_eq_right hx, mul_comm V, inv_mul_cancel_left₀ hR.ne']

/-- **The capacitance of a ball** is `4πR`. -/
theorem conductorCharge_ball {R : ℝ} (hR : 0 < R) (V : ℝ) :
    conductorCharge (fun _ : Fin 1 => {y : Space | radius y ≤ R}) (shellMeasure R)
      (fun _ => V * R) 0 = 4 * π * R * V := by
  have h1 : (shellMeasure R).real {y : Space | radius y ≤ R} = 4 * π := by
    have h2 : (shellMeasure R) {y : Space | radius y ≤ R} = (shellMeasure R) univ :=
      measure_congr (Filter.eventuallyEqSet_univ.2 (ae_shellMeasure hR))
    rw [measureReal_def, h2, shellMeasure,
      Measure.map_apply (measurable_const_smul R) MeasurableSet.univ, preimage_univ,
      ← measureReal_def, sphereMeasure_three_real_univ]
  rw [conductorCharge, setIntegral_const, h1, smul_eq_mul]
  ring

/-! ### Concentric spheres and parallel plates -/

/-- **Two concentric spheres** `a < b`, the inner one at the potential `V`, the outer one at `0`.
The only potential is `V (1/r - 1/b)/(1/a - 1/b)`; the flux through every sphere in between is
the charge `q = 4π V ab/(b - a)`. -/
theorem spherical_capacitor {a b V : ℝ} (ha : 0 < a) (hab : a < b) {φ : Space → ℝ}
    (h2 : ContDiffOn ℝ 2 φ {x | a < radius x ∧ radius x < b})
    (hc : ContinuousOn φ (closure {x | a < radius x ∧ radius x < b}))
    (hL : ∀ x ∈ {x : Space | a < radius x ∧ radius x < b}, laplacian φ x = 0)
    (hin : ∀ x, radius x = a → φ x = V) (hout : ∀ x, radius x = b → φ x = 0) :
    EqOn φ (fun x => V * ((radius x)⁻¹ - b⁻¹) / (a⁻¹ - b⁻¹))
        {x | a < radius x ∧ radius x < b} ∧
      ∀ s, a < s → s < b → ∀ n : Space, radius n = 1 →
        -(deriv (fun t => V * (t⁻¹ - b⁻¹) / (a⁻¹ - b⁻¹)) s) * s ^ 2 * (4 * π)
          = 4 * π * (a * b / (b - a)) * V := by
  set U : Set Space := {x | a < radius x ∧ radius x < b} with hU
  have hb : 0 < b := ha.trans hab
  have hk : a⁻¹ - b⁻¹ ≠ 0 := (sub_pos.2 ((inv_lt_inv₀ hb ha).2 hab)).ne'
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_radius).inter
      (isOpen_lt continuous_radius continuous_const)
  have hUb : Bornology.IsBounded U := by
    refine (isBounded_closedBall (x := (0 : Space)) (r := b)).subset fun x hx => ?_
    exact mem_closedBall_zero_iff.2 ((norm_le_radius x).trans hx.2.le)
  have hcl : closure U ⊆ {x | a ≤ radius x ∧ radius x ≤ b} :=
    closure_minimal (fun x hx => ⟨hx.1.le, hx.2.le⟩)
      ((isClosed_le continuous_const continuous_radius).inter
        (isClosed_le continuous_radius continuous_const))
  have h0 : ∀ x ∈ closure U, x ≠ 0 := fun x hx h => by
    have := (hcl hx).1
    rw [h, radius_eq_zero.2 rfl] at this
    exact absurd this (not_le.2 ha)
  set ψ : Space → ℝ := fun x => V * ((radius x)⁻¹ - b⁻¹) / (a⁻¹ - b⁻¹) with hψ
  have e : ψ = fun x => (V * (4 * π) / (a⁻¹ - b⁻¹)) * newtonKernel x
      + -(V * b⁻¹ / (a⁻¹ - b⁻¹)) := by
    funext x
    have := Real.pi_ne_zero
    simp only [hψ, newtonKernel]
    field_simp
    ring
  have hharm : IsHarmonicOn ψ U := by
    rw [e]
    have h1 : IsHarmonicOn newtonKernel U :=
      ⟨isHarmonicOn_newtonKernel.contDiffOn.mono fun x hx => h0 x (subset_closure hx),
        fun x hx => isHarmonicOn_newtonKernel.laplacian_eq_zero x (h0 x (subset_closure hx))⟩
    have h3 := IsHarmonicOn.add_const_mul (u := fun _ => -(V * b⁻¹ / (a⁻¹ - b⁻¹)))
      ⟨contDiffOn_const, fun y _ => laplacian_const _ y⟩ h1 hUo (V * (4 * π) / (a⁻¹ - b⁻¹))
    simpa only [add_comm] using h3
  have hψc : ContinuousOn ψ (closure U) := fun x hx => by
    have hr : radius x ≠ 0 := (radius_pos (h0 x hx)).ne'
    exact ((continuousAt_const.mul ((continuous_radius.continuousAt.inv₀ hr).sub
      continuousAt_const)).div_const _).continuousWithinAt
  refine ⟨?_, fun s hs _ _ _ => ?_⟩
  · refine eqOn_of_poisson (ρ := 0) hUo hUb h2 hharm.contDiffOn hc hψc
      (fun x hx => by rw [hL x hx, neg_zero, Pi.zero_apply])
      (fun x hx => by rw [hharm.laplacian_eq_zero x hx, neg_zero, Pi.zero_apply])
      fun x hx => ?_
    rw [hUo.frontier_eq] at hx
    obtain ⟨h1, h3⟩ := hcl hx.1
    rcases h1.eq_or_lt with h | h
    · rw [hin x h.symm, hψ]
      dsimp only
      rw [← h, mul_div_assoc, div_self hk, mul_one]
    · rcases h3.eq_or_lt with h' | h'
      · rw [hout x h', hψ]
        dsimp only
        rw [h', sub_self, mul_zero, zero_div]
      · exact absurd ⟨h, h'⟩ hx.2
  · have hs0 : s ≠ 0 := (ha.trans hs).ne'
    have hd : HasDerivAt (fun t => V * (t⁻¹ - b⁻¹) / (a⁻¹ - b⁻¹))
        (V * (-(s ^ 2)⁻¹) / (a⁻¹ - b⁻¹)) s :=
      (((hasDerivAt_inv hs0).sub_const _).const_mul V).div_const _
    rw [hd.deriv]
    have h1 : b - a ≠ 0 := (sub_pos.2 hab).ne'
    have h3 := ha.ne'
    have h4 := hb.ne'
    field_simp

/-- **Parallel plates** at the distance `d`, at the potentials `V` and `0`: the only potential
that depends on `z` alone is `V (1 - z/d)`, with the field `V/d`, which is the surface charge per
area of the first plate. -/
theorem plate_capacitor {d V : ℝ} (hd : 0 < d) {φ E : ℝ → ℝ}
    (hφ : ∀ z, HasDerivAt φ (-E z) z) (hE : ∀ z, HasDerivAt E 0 z) (h0 : φ 0 = V)
    (h1 : φ d = 0) : (∀ z, E z = V / d) ∧ ∀ z, φ z = V * (1 - z / d) := by
  have hEc : ∀ z, E z = E 0 := fun z =>
    is_const_of_deriv_eq_zero (fun z => (hE z).differentiableAt) (fun z => (hE z).deriv) z 0
  have hlin : ∀ z, φ z = V - E 0 * z := by
    intro z
    have hg : ∀ z, HasDerivAt (fun z => φ z + E 0 * z) 0 z := fun z => by
      refine ((hφ z).add ((hasDerivAt_id' z).const_mul (E 0))).congr_deriv ?_
      rw [hEc z, mul_one, neg_add_cancel]
    have := is_const_of_deriv_eq_zero (fun z => (hg z).differentiableAt)
      (fun z => (hg z).deriv) z 0
    rw [h0, mul_zero, add_zero] at this
    exact eq_sub_of_add_eq this
  have hE0 : E 0 = V / d := by
    have := hlin d
    rw [h1] at this
    rw [eq_div_iff hd.ne']
    linarith
  refine ⟨fun z => (hEc z).trans hE0, fun z => ?_⟩
  rw [hlin, hE0]
  field_simp

end PhysicsMath.Electromagnetism.Circuits
