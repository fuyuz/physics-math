module

public import PhysicsMath.Electromagnetism.Maxwell.Postulates
public import PhysicsMath.GaugeTheory.YangMills.GaugeGroups
public import PhysicsMath.GaugeTheory.YangMills.Postulates

/-!
# The `u(1)` theory is Maxwell's

For `n = 1` the potential is `A_μ = i a_μ` with a real `a_μ`, the field strength is
`F_μν = i f_μν`, and with `c = 1/2` the Lagrangian density is that of
`Electromagnetism/Maxwell/`. Hence stationary action here and there are the same condition.

## Physical assumptions
None are added: the theorem relates the two principles of stationary action,
`YangMills.IsStationary` and `Maxwell.IsStationary`.

## Main definitions
- `embed a`: the `u(1)` potential (or current) `i a`

## Main results
- `takesValues_iff_exists_embed`: these are all the `u(1)`-valued potentials
- `fieldStrength_embed`: `F_μν = i f_μν`
- `lagrangianDensity_embed`: the two Lagrangian densities agree
- `isStationary_embed_iff`: stationary action here ↔ `Maxwell.IsStationary`

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §15.1
-/

@[expose] public section

open MeasureTheory Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism
open scoped ContDiff Matrix.Norms.Operator

namespace PhysicsMath.GaugeTheory.YangMills

/-- The real linear map `r ↦ i r` into `u(1)`. -/
noncomputable def iOne : ℝ →ₗ[ℝ] CMatrix 1 :=
  LinearMap.toSpanSingleton ℝ _ (Complex.I • (1 : CMatrix 1))

/-- The inverse map `X ↦ Im X₀₀`. -/
noncomputable def imEntry : CMatrix 1 →ₗ[ℝ] ℝ :=
  Complex.imLm ∘ₗ entryLinearMap ℝ ℂ 0 0

/-- The `u(1)` potential `A_μ = i a_μ` of a real potential `a`. It also turns a real current into a
`u(1)` current. -/
noncomputable def embed (a : Maxwell.Potential) : Potential 1 := fun x μ => iOne (a x μ)

theorem iOne_apply (r : ℝ) : iOne r = r • (Complex.I • (1 : CMatrix 1)) := rfl

@[simp]
theorem imEntry_iOne (r : ℝ) : imEntry (iOne r) = r := by
  simp [imEntry, iOne_apply]

theorem iOne_mem (r : ℝ) : iOne r ∈ (unitaryAlgebra 1).carrier := by
  change star (iOne r) = -(iOne r)
  rw [iOne_apply, star_smul, star_smul, star_one, star_trivial, Complex.star_def, Complex.conj_I,
    neg_smul, smul_neg]

/-- Every element of `u(1)` is `i r` for a real `r`. -/
theorem iOne_imEntry {X : CMatrix 1} (hX : X ∈ (unitaryAlgebra 1).carrier) :
    iOne (imEntry X) = X := by
  have h : star (X 0 0) = -(X 0 0) := by
    have := congrFun (congrFun (show star X = -X from hX) 0) 0
    rwa [star_apply, Matrix.neg_apply] at this
  have hre : (X 0 0).re = 0 := by
    have := congrArg Complex.re h
    rw [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
    linarith
  ext i j
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  rw [iOne_apply, Matrix.smul_apply, Matrix.smul_apply, one_apply_eq]
  apply Complex.ext <;> simp [imEntry, hre]

theorem takesValues_embed (a : Maxwell.Potential) : TakesValues (unitaryAlgebra 1) (embed a) :=
  fun _ _ => iOne_mem _

/-- The `u(1)`-valued potentials are exactly the potentials `i a`. -/
theorem takesValues_iff_exists_embed {A : Potential 1} :
    TakesValues (unitaryAlgebra 1) A ↔ ∃ a, A = embed a := by
  constructor
  · intro h
    exact ⟨fun x μ => imEntry (A x μ),
      funext fun x => funext fun μ => (iOne_imEntry (h x μ)).symm⟩
  · rintro ⟨a, rfl⟩
    exact takesValues_embed a

variable {a j : Maxwell.Potential}

theorem contDiff_embed_iff {m : ℕ∞ω} : ContDiff ℝ m (embed a) ↔ ContDiff ℝ m a := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine contDiff_pi.2 fun μ => ?_
    have := contDiff_linearMap imEntry (contDiff_component h μ)
    simpa only [embed, imEntry_iOne] using this
  · exact contDiff_pi.2 fun μ => contDiff_linearMap iOne (contDiff_pi.1 h μ)

theorem continuous_embed_iff : Continuous (embed a) ↔ Continuous a := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact contDiff_zero.1 (contDiff_embed_iff.1 (contDiff_zero.2 h))
  · exact contDiff_zero.1 (contDiff_embed_iff.2 (contDiff_zero.2 h) : ContDiff ℝ 0 (embed a))

/-- `F_μν = i f_μν`. -/
theorem fieldStrength_embed (ha : Differentiable ℝ a) (x : FourVector) (μ ν : Fin 4) :
    fieldStrength (embed a) x μ ν = iOne (Maxwell.fieldStrength a x μ ν) := by
  have h : ∀ α β : Fin 4, partialDeriv α (fun y => embed a y β) x
      = iOne (partialDeriv α (fun y => a y β) x) := fun α β =>
    partialDeriv_linearMap iOne (differentiableAt_pi.1 (ha x) β)
  have hc : ⁅embed a x μ, embed a x ν⁆ = 0 :=
    (((Commute.refl (Complex.I • (1 : CMatrix 1))).smul_left (a x μ)).smul_right (a x ν)).lie_eq
  rw [fieldStrength, hc, add_zero, h, h, Maxwell.fieldStrength, map_sub]

theorem traceForm_iOne (r s : ℝ) : traceForm 1 (iOne r) (iOne s) = -(r * s) := by
  simp [traceForm_apply, iOne_apply, Matrix.trace, smul_smul, mul_comm]

/-- With `c = 1/2` the Yang–Mills density of `i a` and `i j` is the Maxwell density of `a` and
`j`. -/
theorem lagrangianDensity_embed (ha : Differentiable ℝ a) (x : FourVector) :
    lagrangianDensity (1 / 2) (embed a) (embed j) x = Maxwell.lagrangianDensity a j x := by
  simp only [lagrangianDensity, fieldLagrangian, contract, fieldStrength_embed ha,
    Maxwell.lagrangianDensity, Maxwell.fieldStrengthUp, traceForm_iOne, embed]
  simp only [mul_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  congr 1
  rw [show (1 : ℝ) / 2 / 2 = 1 / 4 by norm_num, neg_mul]
  congr 2
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

theorem embed_add_smul (a b : Maxwell.Potential) (ε : ℝ) :
    embed a + ε • embed b = embed (a + ε • b) := by
  funext x μ
  change iOne (a x μ) + ε • iOne (b x μ) = iOne (a x μ + ε • b x μ)
  rw [map_add, map_smul]

/-- **Maxwell's theory is the `u(1)` case**: the potential `i a` with current `i j` makes the
Yang–Mills action with `c = 1/2` stationary if and only if `a` with current `j` makes the Maxwell
action stationary. -/
theorem isStationary_embed_iff :
    IsStationary (unitaryAlgebra 1) (1 / 2) (embed j) (embed a) ↔ Maxwell.IsStationary j a := by
  constructor
  · intro h
    have ha : ContDiff ℝ 2 a := contDiff_embed_iff.1 h.contDiff
    refine ⟨ha, continuous_embed_iff.1 h.continuous_current, fun b hb hbs => ?_⟩
    have hbs' : HasCompactSupport (embed b) :=
      hbs.comp_left (g := fun v : Fin 4 → ℝ => fun μ => iOne (v μ))
        (funext fun _ => map_zero iOne)
    have := h.stationary (embed b) (contDiff_embed_iff.2 hb) hbs' (takesValues_embed b)
    have hb1 : Differentiable ℝ b := hb.differentiable (by simp)
    simpa only [embed_add_smul, lagrangianDensity_embed (ha.differentiable two_ne_zero),
      lagrangianDensity_embed ((ha.differentiable two_ne_zero).add (hb1.const_smul _))] using this
  · intro h
    refine ⟨contDiff_embed_iff.2 h.contDiff, takesValues_embed a,
      continuous_embed_iff.2 h.continuous_current, takesValues_embed j, fun α hα hαs hαm => ?_⟩
    obtain ⟨b, rfl⟩ := takesValues_iff_exists_embed.1 hαm
    have hb : ContDiff ℝ ∞ b := contDiff_embed_iff.1 hα
    have hbs : HasCompactSupport b := by
      have := hαs.comp_left (g := fun v : Fin 4 → CMatrix 1 => fun μ => imEntry (v μ))
        (funext fun _ => map_zero imEntry)
      simpa only [Function.comp_def, embed, imEntry_iOne] using this
    have ha := h.contDiff.differentiable two_ne_zero
    have hb1 : Differentiable ℝ b := hb.differentiable (by simp)
    simpa only [embed_add_smul, lagrangianDensity_embed ha,
      lagrangianDensity_embed (ha.add (hb1.const_smul _))] using h.stationary b hb hbs

end PhysicsMath.GaugeTheory.YangMills
