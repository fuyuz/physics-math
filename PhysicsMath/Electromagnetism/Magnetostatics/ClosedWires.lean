module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.Electromagnetism.Magnetostatics.ThinWire

/-!
# Two closed thin wires: Neumann's formula and Ampère's forces

For closed wires `γ` and `δ` without common points the vector potential of `δ` has the curl given
by the law of Biot and Savart, and its circulation along `γ`, the flux of the field of `δ` through
the loop `γ`, is `M I` with Neumann's mutual inductance
`M = ∮∮ dγ · dδ / (4π |γ - δ|)`, which is symmetric. The force of `δ` on `γ` is
`-(I₁ I₂/4π) ∮∮ (dγ · dδ) (γ - δ)/|γ - δ|³`: the two forces are opposite and equal, although the
forces between single elements of the wires are not.

## Physical assumptions
- **Thin wires** that carry a stationary current are inputs; the thickness is neglected (an
  approximation). The self-inductance of a thin wire diverges and is not considered.
- The fields are those of the law of Biot and Savart in vacuum.

## Main definitions
- `IsLoop γ T`, `loopPotential I γ T`, `neumannInductance γ T δ S`, `wireForce I γ T B`

## Main results
- `curl_loopPotential`, `divergence_loopPotential`
- `circulation_loopPotential`, `neumannInductance_comm`
- `wireForce_eq`, `wireForce_antisymm`

## References
- F. E. Neumann, *Allgemeine Gesetze der inducirten elektrischen Ströme*, Ann. Phys. **143**, 31
  (1846), doi 10.1002/andp.18461430103
- J. D. Jackson, *Classical Electrodynamics*
-/

@[expose] public section

open MeasureTheory Matrix Set Metric PhysicsMath.Mathematics
open PhysicsMath.Electromagnetism.Electrostatics
open scoped Real Topology

namespace PhysicsMath.Electromagnetism.Magnetostatics

/-- A closed thin wire: a `C¹` curve that returns to its start after the parameter `T`. -/
structure IsLoop (γ : ℝ → Space) (T : ℝ) : Prop where
  /-- The curve is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 γ
  /-- The curve returns to its start. -/
  closed : γ T = γ 0

/-- A circle is a closed wire. -/
theorem isLoop_coil (a h : ℝ) : IsLoop (coil a h) (2 * π) := by
  refine ⟨contDiff_pi.2 fun i => ?_, ?_⟩
  · fin_cases i
    · exact contDiff_const.mul Real.contDiff_cos
    · exact contDiff_const.mul Real.contDiff_sin
    · exact contDiff_const
  · simp [coil]

/-- The vector potential `I ∮ dγ / (4π |x - γ|)` of a thin wire. -/
noncomputable def loopPotential (I : ℝ) (γ : ℝ → Space) (T : ℝ) (x : Space) : Space :=
  fun i => I * ∫ t in (0 : ℝ)..T, newtonKernel (x - γ t) * deriv γ t i

/-- **Neumann's mutual inductance** `∮∮ dγ · dδ / (4π |γ - δ|)`. -/
noncomputable def neumannInductance (γ : ℝ → Space) (T : ℝ) (δ : ℝ → Space) (S : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..S,
    newtonKernel (γ t - δ s) * ∑ i, deriv γ t i * deriv δ s i

/-- The force `I ∮ dγ × B` on a wire in the field `B`. -/
noncomputable def wireForce (I : ℝ) (γ : ℝ → Space) (T : ℝ) (B : Space → Space) : Space :=
  fun i => I * ∫ t in (0 : ℝ)..T, (deriv γ t ⨯₃ B (γ t)) i

variable {γ δ : ℝ → Space} {T S I I₁ I₂ : ℝ} {x : Space}

private theorem continuous_deriv_comp (hγ : IsLoop γ T) (i : Fin 3) :
    Continuous fun t => deriv γ t i :=
  (continuous_apply i).comp (hγ.contDiff.continuous_deriv le_rfl)

private theorem continuousAt_radius_pow_inv {α : Type*} [TopologicalSpace α] {f : α → Space}
    {a : α} (hf : ContinuousAt f a) (h : f a ≠ 0) (n : ℕ) :
    ContinuousAt (fun z => (radius (f z) ^ n)⁻¹) a :=
  ((continuous_radius.continuousAt.comp hf).pow n).inv₀ (pow_ne_zero _ (radius_pos h).ne')

private theorem continuousAt_newtonKernel {α : Type*} [TopologicalSpace α] {f : α → Space}
    {a : α} (hf : ContinuousAt f a) (h : f a ≠ 0) :
    ContinuousAt (fun z => newtonKernel (f z)) a := by
  have := radius_pos h
  exact continuousAt_const.div (continuousAt_const.mul (continuous_radius.continuousAt.comp hf))
    (by positivity)

/-- The derivative of the potential of a wire, at a point off the wire. -/
private theorem partialDeriv_loopPotential (hγ : IsLoop γ T) (hx : ∀ t, x ≠ γ t) (a i : Fin 3) :
    DifferentiableAt ℝ (fun y => loopPotential I γ T y i) x ∧
      partialDeriv a (fun y => loopPotential I γ T y i) x
        = I * ∫ t in (0 : ℝ)..T,
          -((x - γ t) a / (4 * π * radius (x - γ t) ^ 3)) * deriv γ t i := by
  have hγc := hγ.contDiff.continuous
  have hd := continuous_deriv_comp hγ i
  -- a closed ball around `x` that the wire does not meet
  have hK : IsCompact (γ '' uIcc 0 T) := isCompact_uIcc.image hγc
  have hxK : x ∉ γ '' uIcc 0 T := fun ⟨t, _, h⟩ => hx t h.symm
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (hK.isClosed.isOpen_compl.mem_nhds hxK)
  have hne : ∀ y ∈ closedBall x ε, ∀ t ∈ uIcc 0 T, y - γ t ≠ 0 := fun y hy t ht h =>
    hball hy ⟨t, ht, (sub_eq_zero.1 h).symm⟩
  set F' : Space → ℝ → Space →L[ℝ] ℝ := fun y t =>
    deriv γ t i • fderiv ℝ newtonKernel (y - γ t) with hF'
  have hfd : ∀ z : Space, z ≠ 0 → HasFDerivAt newtonKernel (fderiv ℝ newtonKernel z) z :=
    fun z hz => (partialDeriv_newtonKernel hz 0).1.hasFDerivAt
  have hF'c : ContinuousOn (Function.uncurry F') (closedBall x ε ×ˢ uIcc 0 T) := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    have h1 : ContinuousAt (fderiv ℝ newtonKernel) (y - γ t) :=
      (contDiffAt_newtonKernel (hne y hy t ht) (n := 1)).continuousAt_fderiv one_ne_zero
    exact ((hd.continuousAt.comp continuousAt_snd).smul
      (h1.comp_of_eq (continuousAt_fst.sub (hγc.continuousAt.comp continuousAt_snd))
        rfl)).continuousWithinAt
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x ε).prod isCompact_uIcc).exists_bound_of_continuousOn
    hF'c
  have hFc : ∀ y ∈ closedBall x ε,
      ContinuousOn (fun t => newtonKernel (y - γ t) * deriv γ t i) (uIcc 0 T) := fun y hy t ht =>
    ((continuousAt_newtonKernel (continuousAt_const.sub hγc.continuousAt)
      (hne y hy t ht)).mul hd.continuousAt).continuousWithinAt
  have hx' : x ∈ closedBall x ε := mem_closedBall_self hε.le
  have key := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ) (μ := volume) (F := fun y t => newtonKernel (y - γ t) * deriv γ t i) (F' := F')
    (x₀ := x) (a := 0) (b := T) (bound := fun _ => M) (closedBall_mem_nhds x hε)
    (by
      filter_upwards [closedBall_mem_nhds x hε] with y hy
      exact ((hFc y hy).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (hFc x hx').intervalIntegrable
    (((hF'c.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => ⟨hx', ht⟩)).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (ae_of_all _ fun t ht y hy => hM (y, t) ⟨hy, uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const
    (ae_of_all _ fun t ht y hy => by
      refine (((hfd _ (hne y hy t (uIoc_subset_uIcc ht))).comp y
        ((hasFDerivAt_id y).sub_const (γ t))).mul_const (deriv γ t i)).congr_fderiv ?_
      rfl)
  have hA := key.const_mul I
  refine ⟨hA.differentiableAt, ?_⟩
  have hint : IntervalIntegrable (F' x) volume 0 T :=
    (hF'c.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => ⟨hx', ht⟩)).intervalIntegrable
  rw [partialDeriv, show (fun y => loopPotential I γ T y i)
      = fun y => I * ∫ t in (0 : ℝ)..T, newtonKernel (y - γ t) * deriv γ t i from rfl,
    hA.fderiv, _root_.smul_apply, ContinuousLinearMap.intervalIntegral_apply hint, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  have h0 := hne x hx' t ht
  simp only [hF', _root_.smul_apply, smul_eq_mul]
  rw [← partialDeriv, (partialDeriv_newtonKernel h0 a).2, mul_comm]

/-- **The law of Biot and Savart for a thin wire** is the curl of its vector potential. -/
theorem curl_loopPotential (hγ : IsLoop γ T) (hx : ∀ t, x ≠ γ t) :
    curl (loopPotential I γ T) x = loopField I γ T x := by
  have hne : ∀ t, x - γ t ≠ 0 := fun t => sub_ne_zero.2 (hx t)
  have hi : ∀ a b : Fin 3, IntervalIntegrable
      (fun t => -((x - γ t) a / (4 * π * radius (x - γ t) ^ 3)) * deriv γ t b) volume 0 T := by
    intro a b
    refine Continuous.intervalIntegrable (continuous_iff_continuousAt.2 fun t => ?_) _ _
    have hc : ContinuousAt (fun t => x - γ t) t :=
      continuousAt_const.sub hγ.contDiff.continuous.continuousAt
    have h4 : 4 * π * radius (x - γ t) ^ 3 ≠ 0 := by
      have := radius_pos (hne t)
      positivity
    exact ((((continuous_apply a).continuousAt.comp hc).div
      (continuousAt_const.mul ((continuous_radius.continuousAt.comp hc).pow 3)) h4).neg).mul
      (continuous_deriv_comp hγ b).continuousAt
  have key : ∀ a b : Fin 3, partialDeriv a (fun y => loopPotential I γ T y b) x
      - partialDeriv b (fun y => loopPotential I γ T y a) x
      = I / (4 * π) * ∫ t in (0 : ℝ)..T,
        (radius (x - γ t) ^ 3)⁻¹ * (deriv γ t a * (x - γ t) b - deriv γ t b * (x - γ t) a) := by
    intro a b
    rw [(partialDeriv_loopPotential hγ hx a b).2, (partialDeriv_loopPotential hγ hx b a).2,
      ← mul_sub, ← intervalIntegral.integral_sub (hi a b) (hi b a), div_eq_mul_inv I, mul_assoc,
      ← intervalIntegral.integral_const_mul (4 * π)⁻¹]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [div_eq_mul_inv, mul_inv]
    ring
  funext i
  fin_cases i <;>
    simp only [curl, loopField, wireElement, cross_apply, Pi.smul_apply, smul_eq_mul,
      Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, key]

/-- The potential of a closed wire is in the Coulomb gauge. -/
theorem divergence_loopPotential (hγ : IsLoop γ T) (hx : ∀ t, x ≠ γ t) :
    divergence (loopPotential I γ T) x = 0 := by
  have hne : ∀ t, x - γ t ≠ 0 := fun t => sub_ne_zero.2 (hx t)
  have hγc := hγ.contDiff.continuous
  have hcont : ∀ i : Fin 3, Continuous fun t =>
      -((x - γ t) i / (4 * π * radius (x - γ t) ^ 3)) * deriv γ t i := by
    intro i
    refine continuous_iff_continuousAt.2 fun t => ?_
    have hc : ContinuousAt (fun t => x - γ t) t := continuousAt_const.sub hγc.continuousAt
    have h4 : 4 * π * radius (x - γ t) ^ 3 ≠ 0 := by
      have := radius_pos (hne t)
      positivity
    exact ((((continuous_apply i).continuousAt.comp hc).div
      (continuousAt_const.mul ((continuous_radius.continuousAt.comp hc).pow 3)) h4).neg).mul
      (continuous_deriv_comp hγ i).continuousAt
  -- the integrand is minus the derivative of `1/(4π |x - γ|)`
  have hd : ∀ t, HasDerivAt (fun t => -newtonKernel (x - γ t))
      (∑ i, -((x - γ t) i / (4 * π * radius (x - γ t) ^ 3)) * deriv γ t i) t := by
    intro t
    have h1 : HasDerivAt (fun t => x - γ t) (-deriv γ t) t :=
      ((hγ.contDiff.differentiable one_ne_zero t).hasDerivAt).const_sub x
    have h2 := ((partialDeriv_newtonKernel (hne t) 0).1.hasFDerivAt.comp_hasDerivAt t h1).neg
    refine h2.congr_deriv ?_
    rw [fderiv_apply_eq_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(partialDeriv_newtonKernel (hne t) i).2, Pi.neg_apply, smul_eq_mul]
    ring
  have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
    (fun t _ => hd t) ((continuous_finsetSum _ fun i _ => hcont i).intervalIntegrable _ _)
  rw [hγ.closed, sub_self] at h0
  rw [intervalIntegral.integral_finsetSum fun i _ => (hcont i).intervalIntegrable _ _] at h0
  rw [divergence]
  simp only [(partialDeriv_loopPotential hγ hx _ _).2]
  rw [← Finset.mul_sum, h0, mul_zero]

private theorem continuous_neumann_integrand (hγ : IsLoop γ T) (hδ : IsLoop δ S)
    (h : ∀ t s, γ t ≠ δ s) : Continuous fun p : ℝ × ℝ =>
      newtonKernel (γ p.1 - δ p.2) * ∑ i, deriv γ p.1 i * deriv δ p.2 i := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  refine (continuousAt_newtonKernel ((hγ.contDiff.continuous.comp continuous_fst).sub
    (hδ.contDiff.continuous.comp continuous_snd)).continuousAt
    (sub_ne_zero.2 (h _ _))).mul ?_
  exact (continuous_finsetSum _ fun i _ => ((continuous_deriv_comp hγ i).comp continuous_fst).mul
    ((continuous_deriv_comp hδ i).comp continuous_snd)).continuousAt

/-- **The flux of the field of one wire through the other** is `M I`: the circulation of the
vector potential of `δ` along `γ`. -/
theorem circulation_loopPotential (hδ : IsLoop δ S) (h : ∀ t s, γ t ≠ δ s) :
    (∫ t in (0 : ℝ)..T, ∑ i, loopPotential I δ S (γ t) i * deriv γ t i)
      = neumannInductance γ T δ S * I := by
  rw [neumannInductance, mul_comm, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hi : ∀ i : Fin 3, IntervalIntegrable
      (fun s => newtonKernel (γ t - δ s) * deriv δ s i * deriv γ t i) volume 0 S := by
    intro i
    refine Continuous.intervalIntegrable (continuous_iff_continuousAt.2 fun s => ?_) _ _
    exact ((continuousAt_newtonKernel (continuousAt_const.sub hδ.contDiff.continuous.continuousAt)
      (sub_ne_zero.2 (h t s))).mul (continuous_deriv_comp hδ i).continuousAt).mul
      continuousAt_const
  simp only [loopPotential, mul_assoc I, ← intervalIntegral.integral_mul_const]
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun i _ => hi i]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Neumann's symmetry**. -/
theorem neumannInductance_comm (hγ : IsLoop γ T) (hδ : IsLoop δ S) (h : ∀ t s, γ t ≠ δ s) :
    neumannInductance γ T δ S = neumannInductance δ S γ T := by
  rw [neumannInductance, intervalIntegral_intervalIntegral_swap]
  · refine intervalIntegral.integral_congr fun s _ => ?_
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [newtonKernel, radius_sub_comm (γ t) (δ s), mul_comm (deriv γ t _)]
  · exact ((continuous_neumann_integrand hγ hδ h).continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

private theorem continuous_inv_radius_cube (hγ : IsLoop γ T) (hδ : IsLoop δ S)
    (h : ∀ t s, γ t ≠ δ s) :
    Continuous fun p : ℝ × ℝ => (radius (γ p.1 - δ p.2) ^ 3)⁻¹ :=
  continuous_iff_continuousAt.2 fun _ => continuousAt_radius_pow_inv
    ((hγ.contDiff.continuous.comp continuous_fst).sub
      (hδ.contDiff.continuous.comp continuous_snd)).continuousAt (sub_ne_zero.2 (h _ _)) 3

private theorem continuous_sub_apply (hγ : IsLoop γ T) (hδ : IsLoop δ S) (k : Fin 3) :
    Continuous fun p : ℝ × ℝ => (γ p.1 - δ p.2) k :=
  (continuous_apply k).comp ((hγ.contDiff.continuous.comp continuous_fst).sub
    (hδ.contDiff.continuous.comp continuous_snd))

/-- The first term of the double cross product. -/
private noncomputable def forceP (γ δ : ℝ → Space) (i : Fin 3) (t s : ℝ) : ℝ :=
  (radius (γ t - δ s) ^ 3)⁻¹ * (∑ k, deriv γ t k * (γ t - δ s) k) * deriv δ s i

/-- The second term of the double cross product. -/
private noncomputable def forceQ (γ δ : ℝ → Space) (i : Fin 3) (t s : ℝ) : ℝ :=
  (radius (γ t - δ s) ^ 3)⁻¹ * (γ t - δ s) i * ∑ k, deriv γ t k * deriv δ s k

private theorem continuous_forceP (hγ : IsLoop γ T) (hδ : IsLoop δ S) (h : ∀ t s, γ t ≠ δ s)
    (i : Fin 3) : Continuous (Function.uncurry (forceP γ δ i)) :=
  ((continuous_inv_radius_cube hγ hδ h).mul (continuous_finsetSum _ fun k _ =>
    ((continuous_deriv_comp hγ k).comp continuous_fst).mul (continuous_sub_apply hγ hδ k))).mul
    ((continuous_deriv_comp hδ i).comp continuous_snd)

private theorem continuous_forceQ (hγ : IsLoop γ T) (hδ : IsLoop δ S) (h : ∀ t s, γ t ≠ δ s)
    (i : Fin 3) : Continuous (Function.uncurry (forceQ γ δ i)) :=
  ((continuous_inv_radius_cube hγ hδ h).mul (continuous_sub_apply hγ hδ i)).mul
    (continuous_finsetSum _ fun k _ => ((continuous_deriv_comp hγ k).comp continuous_fst).mul
      ((continuous_deriv_comp hδ k).comp continuous_snd))

private theorem cross_wireElement (γ δ : ℝ → Space) (i : Fin 3) (t s : ℝ) :
    (deriv γ t ⨯₃ wireElement δ (γ t) s) i = forceP γ δ i t s - forceQ γ δ i t s := by
  fin_cases i <;> simp only [forceP, forceQ, wireElement, cross_apply, Fin.sum_univ_three,
    Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;> ring

private theorem continuous_wireElement (hδ : IsLoop δ S) (h : ∀ s, x ≠ δ s) (k : Fin 3) :
    Continuous fun s => wireElement δ x s k := by
  have hc : ∀ m : Fin 3, Continuous fun s => (x - δ s) m := fun m =>
    (continuous_apply m).comp (continuous_const.sub hδ.contDiff.continuous)
  have hr : Continuous fun s => (radius (x - δ s) ^ 3)⁻¹ :=
    continuous_iff_continuousAt.2 fun s => continuousAt_radius_pow_inv
      (continuousAt_const.sub hδ.contDiff.continuous.continuousAt) (sub_ne_zero.2 (h s)) 3
  have hd := fun m => continuous_deriv_comp hδ m
  refine hr.mul ?_
  fin_cases k
  · exact ((hd 1).mul (hc 2)).sub ((hd 2).mul (hc 1))
  · exact ((hd 2).mul (hc 0)).sub ((hd 0).mul (hc 2))
  · exact ((hd 0).mul (hc 1)).sub ((hd 1).mul (hc 0))

private theorem cross_loopField (hδ : IsLoop δ S) (h : ∀ t s, γ t ≠ δ s) (i : Fin 3) (t : ℝ) :
    (deriv γ t ⨯₃ loopField I δ S (γ t)) i
      = I / (4 * π) * ∫ s in (0 : ℝ)..S, (forceP γ δ i t s - forceQ γ δ i t s) := by
  have hwire : ∀ k : Fin 3, IntervalIntegrable (fun s => wireElement δ (γ t) s k) volume 0 S :=
    fun k => (continuous_wireElement hδ (h t) k).intervalIntegrable _ _
  have key : ∀ a b : Fin 3,
      deriv γ t a * loopField I δ S (γ t) b - deriv γ t b * loopField I δ S (γ t) a
        = I / (4 * π) * ∫ s in (0 : ℝ)..S,
          (deriv γ t a * wireElement δ (γ t) s b - deriv γ t b * wireElement δ (γ t) s a) := by
    intro a b
    rw [intervalIntegral.integral_sub ((hwire b).const_mul _) ((hwire a).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [loopField]
    ring
  simp only [← cross_wireElement]
  fin_cases i
  · exact key 1 2
  · exact key 2 0
  · exact key 0 1

/-- The first term is a total derivative along the first wire. -/
private theorem integral_forceP (hγ : IsLoop γ T) (hδ : IsLoop δ S) (h : ∀ t s, γ t ≠ δ s)
    (i : Fin 3) : ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..S, forceP γ δ i t s = 0 := by
  have hne : ∀ t s, γ t - δ s ≠ 0 := fun t s => sub_ne_zero.2 (h t s)
  have hPc := continuous_forceP hγ hδ h i
  rw [intervalIntegral_intervalIntegral_swap]
  swap
  · exact (hPc.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  refine (intervalIntegral.integral_congr fun s _ => ?_).trans intervalIntegral.integral_zero
  have hder : ∀ t, HasDerivAt (fun t => -(4 * π) * newtonKernel (γ t - δ s))
      ((radius (γ t - δ s) ^ 3)⁻¹ * ∑ k, deriv γ t k * (γ t - δ s) k) t := by
    intro t
    have h1 : HasDerivAt (fun t => γ t - δ s) (deriv γ t) t :=
      ((hγ.contDiff.differentiable one_ne_zero t).hasDerivAt).sub_const _
    have h2 := ((partialDeriv_newtonKernel (hne t s) 0).1.hasFDerivAt.comp_hasDerivAt t
      h1).const_mul (-(4 * π))
    refine h2.congr_deriv ?_
    rw [fderiv_apply_eq_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(partialDeriv_newtonKernel (hne t s) k).2, smul_eq_mul]
    have := (radius_pos (hne t s)).ne'
    field_simp
  have hG : Continuous (Function.uncurry fun t s =>
      (radius (γ t - δ s) ^ 3)⁻¹ * ∑ k, deriv γ t k * (γ t - δ s) k) :=
    (continuous_inv_radius_cube hγ hδ h).mul (continuous_finsetSum _ fun k _ =>
      ((continuous_deriv_comp hγ k).comp continuous_fst).mul (continuous_sub_apply hγ hδ k))
  have hc := hG.uncurry_right s
  have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
    (fun t _ => hder t) (hc.intervalIntegrable _ _)
  rw [hγ.closed, sub_self] at h0
  simp only [forceP]
  rw [intervalIntegral.integral_mul_const, h0, zero_mul]

/-- **The force between two closed wires**: only the scalar product of the elements and the line
that joins them enter. -/
theorem wireForce_eq (hγ : IsLoop γ T) (hδ : IsLoop δ S) (h : ∀ t s, γ t ≠ δ s) (i : Fin 3) :
    wireForce I₁ γ T (loopField I₂ δ S) i
      = -(I₁ * I₂ / (4 * π)) * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..S,
        (radius (γ t - δ s) ^ 3)⁻¹ * (γ t - δ s) i * ∑ k, deriv γ t k * deriv δ s k := by
  have hPc := continuous_forceP hγ hδ h i
  have hQc := continuous_forceQ hγ hδ h i
  have hIP : Continuous fun t => ∫ s in (0 : ℝ)..S, forceP γ δ i t s :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hPc _ _
  have hIQ : Continuous fun t => ∫ s in (0 : ℝ)..S, forceQ γ δ i t s :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hQc _ _
  have e : ∀ t, ∫ s in (0 : ℝ)..S, (forceP γ δ i t s - forceQ γ δ i t s)
      = (∫ s in (0 : ℝ)..S, forceP γ δ i t s) - ∫ s in (0 : ℝ)..S, forceQ γ δ i t s := fun t =>
    intervalIntegral.integral_sub
      ((hPc.uncurry_left t).intervalIntegrable _ _) ((hQc.uncurry_left t).intervalIntegrable _ _)
  have htot : ∫ t in (0 : ℝ)..T, (deriv γ t ⨯₃ loopField I₂ δ S (γ t)) i
      = -(I₂ / (4 * π)) * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..S, forceQ γ δ i t s := by
    simp only [cross_loopField hδ h, e]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hIP.intervalIntegrable _ _) (hIQ.intervalIntegrable _ _),
      integral_forceP hγ hδ h]
    ring
  simp only [forceQ] at htot
  rw [wireForce, htot]
  ring

/-- **Action equals reaction** for the forces between two closed wires. -/
theorem wireForce_antisymm (hγ : IsLoop γ T) (hδ : IsLoop δ S) (h : ∀ t s, γ t ≠ δ s) :
    wireForce I₁ γ T (loopField I₂ δ S) = -wireForce I₂ δ S (loopField I₁ γ T) := by
  funext i
  have h' : ∀ s t, δ s ≠ γ t := fun s t => (h t s).symm
  rw [Pi.neg_apply, wireForce_eq hγ hδ h, wireForce_eq hδ hγ h', mul_comm I₂ I₁, neg_mul,
    neg_mul, neg_neg]
  have hQc : Continuous fun p : ℝ × ℝ => (radius (γ p.1 - δ p.2) ^ 3)⁻¹ * (γ p.1 - δ p.2) i
      * ∑ k, deriv γ p.1 k * deriv δ p.2 k := by
    have hsub : Continuous fun p : ℝ × ℝ => γ p.1 - δ p.2 :=
      (hγ.contDiff.continuous.comp continuous_fst).sub
        (hδ.contDiff.continuous.comp continuous_snd)
    refine ((continuous_iff_continuousAt.2 fun p => continuousAt_radius_pow_inv
      hsub.continuousAt (sub_ne_zero.2 (h _ _)) 3).mul ((continuous_apply i).comp hsub)).mul ?_
    exact continuous_finsetSum _ fun k _ =>
      ((continuous_deriv_comp hγ k).comp continuous_fst).mul
        ((continuous_deriv_comp hδ k).comp continuous_snd)
  have hswap : (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..S,
        (radius (γ t - δ s) ^ 3)⁻¹ * (γ t - δ s) i * ∑ k, deriv γ t k * deriv δ s k)
      = -∫ s in (0 : ℝ)..S, ∫ t in (0 : ℝ)..T,
        (radius (δ s - γ t) ^ 3)⁻¹ * (δ s - γ t) i * ∑ k, deriv δ s k * deriv γ t k := by
    rw [intervalIntegral_intervalIntegral_swap]
    · rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [radius_sub_comm (δ s) (γ t), mul_comm (deriv δ s _), Pi.sub_apply]
      ring
    · exact (hQc.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [hswap, mul_neg, neg_neg]

end PhysicsMath.Electromagnetism.Magnetostatics
