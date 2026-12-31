module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import PhysicsMath.Mathematics.LevelSetChart

/-!
# Gibbs' phase rule: the dimension of coexistence

Each phase `α` of a system of the substances `ι` is described by its pressure `p α (T, μ)` as a
function of the temperature and the chemical potentials, with `dp = s dT + ∑ nᵢ dμᵢ`: `s` is the
density of entropy and `nᵢ` that of the substance `i`. Phases coexist where their pressures are
equal. If `P` phases coexist at a point where the `P - 1` differences of the vectors `(s, n)` are
linearly independent, then near the point the set of coexistence of all of them has the dimension
`F = r + 2 - P`, with `r` substances. So `P ≤ r + 2`.

## Physical assumptions
- Every phase has a pressure `p (T, μ)`, strictly differentiable at the point, with the derivative
  of Gibbs and Duhem (`gibbsDuhemForm`); this holds if it is continuously differentiable. The
  densities are inputs.
- Phases coexist exactly if they have the same `T`, `μ` and pressure
  (`PhaseEquilibrium.lean` derives this from equilibrium).

## Main results
- `card_le_of_linearIndependent`: `P ≤ r + 2`
- `exists_coexistence_chart`: `F = r + 2 - P`, the set of coexistence near the point
- `eventually_eq_of_coexistence`: for `P = r + 2` the point is isolated (the triple point)
- `densities_dot_tangent_eq_zero`: `∑ (n α - n β) dμ + (s α - s β) dT = 0`
- `clausius_clapeyron_of_densities`: for one substance, `p' (v α - v β) = σ α - σ β`

## Not covered
Critical points, where phases become identical, reactions between the substances, and whether
the coexisting phases are stable against others.

## References
- J. W. Gibbs, *On the Equilibrium of Heterogeneous Substances*, Trans. Conn. Acad. Arts Sci.
  **3**, 108 and 343 (1875–1878)
-/

@[expose] public section

open Set Filter Finset Module PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.Thermodynamics.PhaseRule

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The linear form `(dT, dμ) ↦ s dT + ∑ nᵢ dμᵢ` of Gibbs and Duhem, for the densities `s` of
entropy and `n` of matter: the derivative of the pressure of a phase. -/
noncomputable def gibbsDuhemForm (s : ℝ) (n : ι → ℝ) : ℝ × (ι → ℝ) →L[ℝ] ℝ :=
  s • ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)
    + ∑ i, n i • (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))

theorem gibbsDuhemForm_apply (s : ℝ) (n : ι → ℝ) (v : ℝ × (ι → ℝ)) :
    gibbsDuhemForm s n v = s * v.1 + ∑ i, n i * v.2 i := by
  simp [gibbsDuhemForm]

/-- The form determines the densities. -/
private noncomputable def gibbsDuhemLinear : ℝ × (ι → ℝ) →ₗ[ℝ] (ℝ × (ι → ℝ) →L[ℝ] ℝ) where
  toFun d := gibbsDuhemForm d.1 d.2
  map_add' a b := by
    ext v <;>
      simp [gibbsDuhemForm_apply, add_mul, sum_add_distrib]
  map_smul' c a := by
    ext v <;>
      simp [gibbsDuhemForm_apply, mul_assoc, mul_sum]

private theorem ker_gibbsDuhemLinear :
    LinearMap.ker (gibbsDuhemLinear (ι := ι)) = ⊥ := by
  classical
  refine LinearMap.ker_eq_bot'.2 fun d hd => Prod.ext ?_ (funext fun i => ?_)
  · have h := congrArg (fun f : ℝ × (ι → ℝ) →L[ℝ] ℝ => f (1, 0)) hd
    simpa [gibbsDuhemLinear, gibbsDuhemForm_apply] using h
  · have h := congrArg (fun f : ℝ × (ι → ℝ) →L[ℝ] ℝ => f (0, Pi.single i 1)) hd
    simpa [gibbsDuhemLinear, gibbsDuhemForm_apply, Pi.single_apply] using h

variable {p : κ → ℝ × (ι → ℝ) → ℝ} {s : κ → ℝ} {n : κ → ι → ℝ} {y₀ : ℝ × (ι → ℝ)} {α₀ : κ}

/-- The differences of the pressures of the other phases and the phase `α₀`. -/
private def pressureDiff (p : κ → ℝ × (ι → ℝ) → ℝ) (α₀ : κ) (y : ℝ × (ι → ℝ)) :
    {β : κ // β ≠ α₀} → ℝ :=
  fun β => p β y - p α₀ y

private noncomputable def diffForm (s : κ → ℝ) (n : κ → ι → ℝ) (α₀ : κ) :
    ℝ × (ι → ℝ) →L[ℝ] ({β : κ // β ≠ α₀} → ℝ) :=
  ContinuousLinearMap.pi fun β => gibbsDuhemForm (s β) (n β) - gibbsDuhemForm (s α₀) (n α₀)

omit [Fintype κ] in
private theorem hasStrictFDerivAt_pressureDiff
    (hp : ∀ α, HasStrictFDerivAt (p α) (gibbsDuhemForm (s α) (n α)) y₀) :
    HasStrictFDerivAt (pressureDiff p α₀) (diffForm s n α₀) y₀ :=
  hasStrictFDerivAt_pi.2 fun β => (hp β).sub (hp α₀)

/-- The differences of the densities are linearly independent: the regularity condition. -/
private theorem surjective_diffForm
    (hind : LinearIndependent ℝ fun β : {β : κ // β ≠ α₀} => (s β - s α₀, n β - n α₀)) :
    Function.Surjective (diffForm s n α₀) := by
  classical
  have hforms : LinearIndependent ℝ fun β : {β : κ // β ≠ α₀} =>
      gibbsDuhemForm (s β) (n β) - gibbsDuhemForm (s α₀) (n α₀) := by
    have h : (fun β : {β : κ // β ≠ α₀} =>
        gibbsDuhemForm (s β) (n β) - gibbsDuhemForm (s α₀) (n α₀))
        = gibbsDuhemLinear ∘ fun β : {β : κ // β ≠ α₀} => (s β - s α₀, n β - n α₀) :=
      funext fun β => (map_sub gibbsDuhemLinear (s β.1, n β.1) (s α₀, n α₀)).symm
    rw [h]
    exact hind.map' gibbsDuhemLinear ker_gibbsDuhemLinear
  -- a functional that vanishes on the range is a vanishing combination of the forms
  have hrange : LinearMap.range (diffForm s n α₀).toLinearMap = ⊤ := by
    by_contra h
    obtain ⟨φ, hφ, hker⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 h)
      inferInstance
    have h0 : ∑ β, φ (Pi.single β 1) •
        (gibbsDuhemForm (s β.1) (n β.1) - gibbsDuhemForm (s α₀) (n α₀)) = 0 := by
      refine ContinuousLinearMap.ext fun v => ?_
      have hv : φ (diffForm s n α₀ v) = 0 := by
        have : φ (diffForm s n α₀ v) ∈ Submodule.map φ (diffForm s n α₀).toLinearMap.range :=
          Submodule.mem_map_of_mem (LinearMap.mem_range_self _ v)
        rwa [hker, Submodule.mem_bot] at this
      rw [pi_eq_sum_univ' (diffForm s n α₀ v), map_sum] at hv
      simp only [map_smul, smul_eq_mul] at hv
      rw [_root_.sum_apply, _root_.zero_apply, ← hv]
      exact sum_congr rfl fun β _ => by
        rw [_root_.smul_apply, smul_eq_mul, mul_comm, diffForm, ContinuousLinearMap.pi_apply]
    refine hφ (LinearMap.pi_ext' fun β => LinearMap.ext_ring ?_)
    exact Fintype.linearIndependent_iff.1 hforms _ h0 β
  exact LinearMap.range_eq_top.1 hrange

omit [Fintype ι] [Fintype κ] in
private theorem mem_coexistence_iff (y : ℝ × (ι → ℝ)) :
    (∀ α β, p α y = p β y) ↔ pressureDiff p α₀ y = 0 := by
  refine ⟨fun h => funext fun β => sub_eq_zero.2 (h _ _), fun h α β => ?_⟩
  have h1 : ∀ γ, p γ y = p α₀ y := fun γ => by
    rcases eq_or_ne γ α₀ with rfl | hγ
    · rfl
    exact sub_eq_zero.1 (congrFun h ⟨γ, hγ⟩)
  rw [h1 α, h1 β]

private theorem finrank_ker_diffForm_add
    (hind : LinearIndependent ℝ fun β : {β : κ // β ≠ α₀} => (s β - s α₀, n β - n α₀)) :
    finrank ℝ (LinearMap.ker (diffForm s n α₀).toLinearMap) + Fintype.card κ
      = Fintype.card ι + 2 := by
  classical
  have h := (diffForm s n α₀).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (surjective_diffForm hind), finrank_top,
    finrank_fintype_fun_eq_card, finrank_prod, finrank_self, finrank_fintype_fun_eq_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq] at h
  have hκ : 0 < Fintype.card κ := Fintype.card_pos_iff.2 ⟨α₀⟩
  omega

/-- **Gibbs' phase rule**, the bound: if the differences of the densities of `P` coexisting phases
are linearly independent, then `P ≤ r + 2`. -/
theorem card_le_of_linearIndependent
    (hind : LinearIndependent ℝ fun β : {β : κ // β ≠ α₀} => (s β - s α₀, n β - n α₀)) :
    Fintype.card κ ≤ Fintype.card ι + 2 :=
  (Nat.le_add_left _ _).trans_eq (finrank_ker_diffForm_add hind)

/-- **Gibbs' phase rule** `F = r + 2 - P`. Near a point `y₀` where the `P` phases have the same
pressure and the differences of their densities are linearly independent, the set on which all
coexist is homeomorphic to a neighbourhood `V` of zero in a space `K` of the dimension `F`. The
space `K` consists of the directions `(dT, dμ)` along which all pressures change equally, and it
is the tangent space of the set of coexistence. -/
theorem exists_coexistence_chart
    (hp : ∀ α, HasStrictFDerivAt (p α) (gibbsDuhemForm (s α) (n α)) y₀)
    (hco : ∀ α β, p α y₀ = p β y₀)
    (hind : LinearIndependent ℝ fun β : {β : κ // β ≠ α₀} => (s β - s α₀, n β - n α₀)) :
    ∃ K : Submodule ℝ (ℝ × (ι → ℝ)), finrank ℝ K + Fintype.card κ = Fintype.card ι + 2
      ∧ (∀ v, v ∈ K ↔ ∀ α β, gibbsDuhemForm (s α) (n α) v = gibbsDuhemForm (s β) (n β) v)
      ∧ ∃ (U : Set (ℝ × (ι → ℝ))) (V : Set K) (φ : K → ℝ × (ι → ℝ)), IsOpen U ∧ y₀ ∈ U
        ∧ IsOpen V ∧ 0 ∈ V ∧ φ 0 = y₀ ∧ HasStrictFDerivAt φ K.subtypeL 0
        ∧ ∃ Φ : V ≃ₜ ↥(U ∩ {y | ∀ α β, p α y = p β y}), ∀ k : V, (Φ k : ℝ × (ι → ℝ)) = φ k := by
  classical
  refine ⟨LinearMap.ker (diffForm s n α₀).toLinearMap, finrank_ker_diffForm_add hind,
    fun v => ?_, ?_⟩
  · rw [LinearMap.mem_ker]
    refine ⟨fun h α β => ?_, fun h => funext fun β => sub_eq_zero.2 (h _ _)⟩
    have h1 : ∀ γ, gibbsDuhemForm (s γ) (n γ) v = gibbsDuhemForm (s α₀) (n α₀) v := fun γ => by
      rcases eq_or_ne γ α₀ with rfl | hγ
      · rfl
      exact sub_eq_zero.1 (congrFun h ⟨γ, hγ⟩)
    rw [h1 α, h1 β]
  · have hset : {y | ∀ α β, p α y = p β y} = {y | pressureDiff p α₀ y = pressureDiff p α₀ y₀} := by
      ext y
      rw [mem_ofPred_eq, mem_ofPred_eq, (mem_coexistence_iff (α₀ := α₀) y₀).1 hco,
        mem_coexistence_iff (α₀ := α₀)]
    rw [hset]
    exact exists_levelSet_chart (hasStrictFDerivAt_pressureDiff hp) (surjective_diffForm hind)

/-- **The point of the largest number of phases is isolated**: for `P = r + 2` phases with
independent differences of densities, such as the triple point of one substance, no other point
nearby has all of them in coexistence. -/
theorem eventually_eq_of_coexistence
    (hp : ∀ α, HasStrictFDerivAt (p α) (gibbsDuhemForm (s α) (n α)) y₀)
    (hco : ∀ α β, p α y₀ = p β y₀)
    (hind : LinearIndependent ℝ fun β : {β : κ // β ≠ α₀} => (s β - s α₀, n β - n α₀))
    (hcard : Fintype.card κ = Fintype.card ι + 2) :
    ∀ᶠ y in 𝓝 y₀, (∀ α β, p α y = p β y) → y = y₀ := by
  obtain ⟨K, hK, -, U, V, φ, hU, hy₀, -, h0, hφ0, -, Φ, hΦ⟩ :=
    exists_coexistence_chart hp hco hind
  have hbot : K = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  filter_upwards [hU.mem_nhds hy₀] with y hy h
  have hk : ((Φ.symm ⟨y, hy, h⟩ : V) : K) = 0 :=
    Subtype.ext ((Submodule.mem_bot ℝ).1 (hbot ▸ (Φ.symm ⟨y, hy, h⟩ : V).1.2))
  have h1 := hΦ (Φ.symm ⟨y, hy, h⟩)
  rwa [Φ.apply_symm_apply, hk, hφ0] at h1

omit [Fintype κ] in
/-- **Along a curve of coexistence** of two phases `α` and `β`,
`∑ (n α - n β) dμ + (s α - s β) dT = 0`. -/
theorem densities_dot_tangent_eq_zero {α β : κ} {γ : ℝ → ℝ × (ι → ℝ)} {t : ℝ}
    {γ' : ℝ × (ι → ℝ)} (hγ : HasDerivAt γ γ' t)
    (hα : HasFDerivAt (p α) (gibbsDuhemForm (s α) (n α)) (γ t))
    (hβ : HasFDerivAt (p β) (gibbsDuhemForm (s β) (n β)) (γ t))
    (hco : ∀ᶠ r in 𝓝 t, p α (γ r) = p β (γ r)) :
    ∑ i, (n α i - n β i) * γ'.2 i + (s α - s β) * γ'.1 = 0 := by
  have h := (hα.comp_hasDerivAt t hγ).unique
    ((hβ.comp_hasDerivAt t hγ).congr_of_eventuallyEq hco)
  rw [gibbsDuhemForm_apply, gibbsDuhemForm_apply] at h
  simp only [sub_mul, sum_sub_distrib]
  linear_combination h

/-- **The equation of Clausius and Clapeyron** for one substance, from the densities: along the
curve `μ = m T` on which two phases coexist, the pressure `P` has the slope with
`P' (1/n α - 1/n β) = s α/n α - s β/n β`, the differences of the volume and of the entropy per
particle. -/
theorem clausius_clapeyron_of_densities {pα pβ : ℝ × (Unit → ℝ) → ℝ} {sα sβ nα nβ T P' m' : ℝ}
    {m P : ℝ → ℝ} (hm : HasDerivAt m m' T)
    (hα : HasFDerivAt pα (gibbsDuhemForm sα fun _ => nα) (T, fun _ => m T))
    (hβ : HasFDerivAt pβ (gibbsDuhemForm sβ fun _ => nβ) (T, fun _ => m T))
    (hPα : ∀ᶠ t in 𝓝 T, P t = pα (t, fun _ => m t))
    (hPβ : ∀ᶠ t in 𝓝 T, P t = pβ (t, fun _ => m t)) (hP : HasDerivAt P P' T)
    (hnα : nα ≠ 0) (hnβ : nβ ≠ 0) :
    P' * (nα⁻¹ - nβ⁻¹) = sα / nα - sβ / nβ := by
  have hγ : HasDerivAt (fun t : ℝ => (t, fun _ : Unit => m t)) (1, fun _ => m') T :=
    (hasDerivAt_id T).prodMk (hasDerivAt_pi.2 fun _ => hm)
  have key : ∀ (q : ℝ × (Unit → ℝ) → ℝ) (σ ν : ℝ),
      HasFDerivAt q (gibbsDuhemForm σ fun _ => ν) (T, fun _ => m T) →
      (∀ᶠ t in 𝓝 T, P t = q (t, fun _ => m t)) → P' = σ + ν * m' := by
    intro q σ ν hq hPq
    have h := hP.unique ((hq.comp_hasDerivAt (f := fun t => (t, fun _ => m t)) T hγ
      ).congr_of_eventuallyEq hPq)
    simpa [gibbsDuhemForm_apply] using h
  have h1 := key pα sα nα hα hPα
  have h2 := key pβ sβ nβ hβ hPβ
  have e1 : P' / nα = sα / nα + m' := by rw [h1]; field_simp
  have e2 : P' / nβ = sβ / nβ + m' := by rw [h2]; field_simp
  rw [mul_sub, ← div_eq_mul_inv, ← div_eq_mul_inv, e1, e2]
  ring

end PhysicsMath.Thermodynamics.PhaseRule
