module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Dynamics.Ergodic.Ergodic
public import PhysicsMath.ClassicalMechanics.Chaos.CatMap
public import PhysicsMath.Mathematics.DenseSpanLimit
public import PhysicsMath.Mathematics.TorusCharacters

/-!
# The cat map is mixing: relaxation to equilibrium in a reversible motion

For all square integrable `f` and `g`, `∫ f(Aⁿx) g(x) dx → ∫ f ∫ g`. So for an initial
probability density `ρ₀` the mean value of every `f` tends to its equilibrium value `∫ f`, although
the motion is reversible and the density `ρ₀ ∘ A⁻ⁿ` itself does not converge to the uniform
one: its distance from `1` stays the same. It follows that the map is ergodic and that almost
every orbit is dense, although the periodic orbits are dense too.

## Physical assumptions
The map is a model (`CatMap`). Time is discrete. The state at time `0` has a probability density.

## Main results
- `tendsto_integral_comp_iterate_catMap`: **mixing**
- `tendsto_measureReal_preimage_catMap_inter`: mixing for sets
- `ergodic_catMap`, `ae_dense_orbit_catMap`
- `tendsto_mean_iterate_catMap`: relaxation of mean values from any initial density
- `integral_norm_sq_density_sub_one`: the density itself does not approach the uniform one

## References
- R. M. May, *Simple mathematical models with very complicated dynamics*, Nature **261**, 459
  (1976)
- J. v. Neumann, *Proof of the quasi-ergodic hypothesis*, Proc. Natl. Acad. Sci. **18**, 70 (1932)
-/

@[expose] public section

open Matrix MeasureTheory Function Filter UnitAddTorus PhysicsMath.Mathematics
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace PhysicsMath.ClassicalMechanics.Chaos

/-- A frequency vector other than zero is mapped to a given vector at most once. -/
private theorem subsingleton_catMatrix_pow_mulVec {k : Fin 2 → ℤ} (hk : k ≠ 0)
    (m : Fin 2 → ℤ) : {n : ℕ | (catMatrix ^ n) *ᵥ k = m}.Subsingleton := by
  have key : ∀ a b : ℕ, a < b → (catMatrix ^ a) *ᵥ k = (catMatrix ^ b) *ᵥ k → False := by
    intro a b hab h
    have hdet : (catMatrix ^ a).det ≠ 0 := by
      rw [det_pow, det_catMatrix, one_pow]
      exact one_ne_zero
    have h0 : (catMatrix ^ a) *ᵥ ((catMatrix ^ (b - a) - 1) *ᵥ k) = 0 := by
      rw [mulVec_mulVec, mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hab.le, sub_mulVec, ← h,
        sub_self]
    exact hk (eq_zero_of_mulVec_eq_zero
      (det_catMatrix_pow_sub_one_ne_zero (Nat.sub_ne_zero_of_lt hab))
      (eq_zero_of_mulVec_eq_zero hdet h0))
  intro a ha b hb
  rcases lt_trichotomy a b with h | h | h
  · exact (key a b h (ha.trans hb.symm)).elim
  · exact h
  · exact (key b a h (hb.trans ha.symm)).elim

/-- The composition with `Aⁿ` as an isometry of `L²`. -/
noncomputable def catKoopman (n : ℕ) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2))) :=
  (Lp.compMeasurePreservingₗᵢ ℂ catMap^[n]
    (measurePreserving_catMap.iterate n)).toContinuousLinearMap

theorem coeFn_catKoopman (n : ℕ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))) :
    catKoopman n f =ᵐ[volume] f ∘ catMap^[n] :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_catMap.iterate n)

private theorem catKoopman_torusCharacter (n : ℕ) (k : Fin 2 → ℤ) :
    catKoopman n (torusCharacter k) = torusCharacter ((catMatrix ^ n) *ᵥ k) := by
  refine Lp.ext ?_
  have h1 := (measurePreserving_catMap.iterate n).quasiMeasurePreserving.ae_eq_comp
    (coeFn_torusCharacter k)
  filter_upwards [coeFn_catKoopman n (torusCharacter k), h1,
    coeFn_torusCharacter ((catMatrix ^ n) *ᵥ k)] with x h2 h3 h4
  have hsymm : (catMatrix ^ n)ᵀ = catMatrix ^ n := by
    have h : catMatrixᵀ = catMatrix := by decide
    rw [transpose_pow, h]
  rw [h2, h3, h4, Function.comp_apply, iterate_catMap, mFourier_torusMap, hsymm]

/-- The correlations of two characters tend to the product of their means. -/
private theorem tendsto_inner_torusCharacter (j k : Fin 2 → ℤ) :
    Tendsto (fun n => ⟪torusCharacter j, catKoopman n (torusCharacter k)⟫_ℂ) atTop
      (𝓝 (⟪torusCharacter j, torusCharacter 0⟫_ℂ * ⟪torusCharacter 0, torusCharacter k⟫_ℂ)) := by
  simp only [catKoopman_torusCharacter, inner_torusCharacter]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  refine tendsto_const_nhds.congr' ?_
  rw [ite_eq_right hk.symm, mul_zero, ← Nat.cofinite_eq_atTop]
  filter_upwards [(subsingleton_catMatrix_pow_mulVec hk j).finite.eventually_cofinite_notMem]
    with n hn
  rw [ite_eq_right fun h => hn h.symm]

/-- Mixing in `L²`: `⟨g, f ∘ Aⁿ⟩ → ⟨g, 1⟩ ⟨1, f⟩`. -/
theorem tendsto_inner_catKoopman (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))) :
    Tendsto (fun n => ⟪g, catKoopman n f⟫_ℂ) atTop
      (𝓝 (⟪g, torusCharacter 0⟫_ℂ * ⟪torusCharacter 0, f⟫_ℂ)) := by
  have hdense := span_torusCharacter_closure_eq_top (d := Fin 2)
  have hnorm : ∀ n, ‖catKoopman n‖ ≤ 1 := fun n =>
    LinearIsometry.norm_toContinuousLinearMap_le _
  -- first for a character `f` and every `g`
  have h1 : ∀ k, ∀ g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2))),
      Tendsto (fun n => ⟪g, catKoopman n (torusCharacter k)⟫_ℂ) atTop
        (𝓝 (⟪g, torusCharacter 0⟫_ℂ * ⟪torusCharacter 0, torusCharacter k⟫_ℂ)) := by
    intro k g
    have h := tendsto_of_dense_span
      (T := fun n => innerSL ℂ (catKoopman n (torusCharacter k)))
      (S := conj ⟪torusCharacter 0, torusCharacter k⟫_ℂ •
        innerSL ℂ (torusCharacter (d := Fin 2) 0))
      (C := ‖torusCharacter (d := Fin 2) k‖) (fun n => by
        rw [innerSL_apply_norm]
        exact ((catKoopman n).le_of_opNorm_le (hnorm n) _).trans_eq (one_mul _))
      hdense (by
        rintro _ ⟨j, rfl⟩
        have h := (Complex.continuous_conj.tendsto _).comp (tendsto_inner_torusCharacter j k)
        have e : conj (⟪torusCharacter j, torusCharacter 0⟫_ℂ
              * ⟪torusCharacter 0, torusCharacter k⟫_ℂ)
            = conj ⟪torusCharacter (d := Fin 2) 0, torusCharacter k⟫_ℂ
              * ⟪torusCharacter (d := Fin 2) 0, torusCharacter j⟫_ℂ := by
          rw [map_mul, inner_conj_symm (torusCharacter (d := Fin 2) 0) (torusCharacter j),
            mul_comm]
        rw [e] at h
        exact h.congr fun n => inner_conj_symm _ _) g
    have h' := (Complex.continuous_conj.tendsto _).comp h
    have e : conj (conj ⟪torusCharacter (d := Fin 2) 0, torusCharacter k⟫_ℂ
          * ⟪torusCharacter (d := Fin 2) 0, g⟫_ℂ)
        = ⟪g, torusCharacter 0⟫_ℂ * ⟪torusCharacter 0, torusCharacter k⟫_ℂ := by
      rw [map_mul, Complex.conj_conj, inner_conj_symm g (torusCharacter (d := Fin 2) 0),
        mul_comm]
    simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul] at h'
    rw [e] at h'
    exact h'.congr fun n => inner_conj_symm _ _
  -- then for every `f`
  exact tendsto_of_dense_span (T := fun n => (innerSL ℂ g).comp (catKoopman n))
    (S := ⟪g, torusCharacter 0⟫_ℂ • innerSL ℂ (torusCharacter (d := Fin 2) 0))
    (C := ‖g‖) (fun n => by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [innerSL_apply_norm]
      exact mul_le_of_le_one_right (norm_nonneg _) (hnorm n))
    hdense (by
      rintro _ ⟨k, rfl⟩
      exact h1 k g) f

/-- **The cat map is mixing**: correlations of square integrable functions tend to the product of
the means. -/
theorem tendsto_integral_comp_iterate_catMap {f g : UnitAddTorus (Fin 2) → ℂ}
    (hf : MemLp f 2) (hg : MemLp g 2) :
    Tendsto (fun n => ∫ x, f (catMap^[n] x) * g x) atTop (𝓝 ((∫ x, f x) * ∫ x, g x)) := by
  have hg' : MemLp (fun x => conj (g x)) 2 := hg.star
  have hone : (torusCharacter (d := Fin 2) 0 : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume] fun _ => 1 :=
    (coeFn_torusCharacter 0).mono fun x hx => by rw [hx, mFourier_zero, one_apply]
  have h := tendsto_inner_catKoopman (hf.toLp f) (hg'.toLp _)
  have e1 : ∀ n, ⟪hg'.toLp _, catKoopman n (hf.toLp f)⟫_ℂ = ∫ x, f (catMap^[n] x) * g x := by
    intro n
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    have h1 := (measurePreserving_catMap.iterate n).quasiMeasurePreserving.ae_eq_comp
      hf.coeFn_toLp
    filter_upwards [coeFn_catKoopman n (hf.toLp f), h1, hg'.coeFn_toLp] with x h2 h3 h4
    rw [h2, h3, h4, RCLike.inner_apply, RCLike.conj_conj, Function.comp_apply]
  have e2 : ⟪hg'.toLp _, torusCharacter (d := Fin 2) 0⟫_ℂ = ∫ x, g x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg'.coeFn_toLp, hone] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, RCLike.conj_conj, one_mul]
  have e3 : ⟪torusCharacter (d := Fin 2) 0, hf.toLp f⟫_ℂ = ∫ x, f x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hone] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, map_one, mul_one]
  simp only [e1, e2, e3] at h
  rwa [mul_comm]

/-- **Mixing for sets**: the fraction of the states of `t` that are in `s` after `n` steps tends
to the area of `s`. -/
theorem tendsto_measureReal_preimage_catMap_inter {s t : Set (UnitAddTorus (Fin 2))}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    Tendsto (fun n => volume.real (catMap^[n] ⁻¹' s ∩ t)) atTop
      (𝓝 (volume.real s * volume.real t)) := by
  have hL : ∀ u : Set (UnitAddTorus (Fin 2)), MeasurableSet u →
      MemLp (u.indicator fun _ => (1 : ℂ)) 2 := fun u hu =>
    (memLp_const 1).indicator hu.nullMeasurableSet
  have hI : ∀ u : Set (UnitAddTorus (Fin 2)), MeasurableSet u →
      ∫ x, u.indicator (fun _ => (1 : ℂ)) x = (volume.real u : ℂ) := by
    intro u hu
    rw [integral_indicator_const _ hu, Complex.real_smul, mul_one]
  have h := tendsto_integral_comp_iterate_catMap (hL s hs) (hL t ht)
  rw [hI s hs, hI t ht, ← Complex.ofReal_mul] at h
  refine (Complex.continuous_re.tendsto _ |>.comp h).congr fun n => ?_
  have e : (fun x => s.indicator (fun _ => (1 : ℂ)) (catMap^[n] x) * t.indicator (fun _ => 1) x)
      = (catMap^[n] ⁻¹' s ∩ t).indicator fun _ => 1 := by
    funext x
    by_cases h1 : catMap^[n] x ∈ s <;> by_cases h2 : x ∈ t <;> simp [h1, h2]
  rw [Function.comp_apply, e, hI _ (((measurePreserving_catMap.iterate n).measurable hs).inter ht),
    Complex.ofReal_re]

/-- **The cat map is ergodic.** -/
theorem ergodic_catMap : Ergodic catMap := by
  refine Ergodic.of_preimage_eq measurePreserving_catMap fun s hs hinv => ?_
  have hit : ∀ n, catMap^[n] ⁻¹' s = s := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ, Set.preimage_comp, ih, hinv]
  have h := tendsto_measureReal_preimage_catMap_inter hs hs
  simp only [hit, Set.inter_self] at h
  have h2 : volume.real s = volume.real s * volume.real s :=
    tendsto_nhds_unique tendsto_const_nhds h
  have h3 : volume.real s * (volume.real s - 1) = 0 := by
    rw [mul_sub, mul_one, ← h2, sub_self]
  have huniv : volume (Set.univ : Set (UnitAddTorus (Fin 2))) = 1 := by
    simp [volume_pi, Measure.pi_univ, AddCircle.measure_univ]
  have hfin : volume s ≠ ∞ :=
    ne_top_of_le_ne_top (huniv ▸ ENNReal.one_ne_top) (measure_mono (Set.subset_univ s))
  refine eventuallyEmptyOrUniv_iff'.2 ?_
  rcases mul_eq_zero.1 h3 with h0 | h1
  · exact Or.inl (ae_eq_empty.2 ((measureReal_eq_zero_iff hfin).1 h0))
  · refine Or.inr (ae_eq_univ.2 ?_)
    have h4 : volume s = 1 := (ENNReal.toReal_eq_one_iff _).1 (sub_eq_zero.1 h1)
    rw [measure_compl hs hfin, huniv, h4, tsub_self]

/-- **Almost every orbit is dense**, although the periodic points are dense too. -/
theorem ae_dense_orbit_catMap :
    ∀ᵐ x : UnitAddTorus (Fin 2), Dense (Set.range fun n => catMap^[n] x) := by
  have hb := TopologicalSpace.isBasis_countableBasis (UnitAddTorus (Fin 2))
  have h : ∀ᵐ x : UnitAddTorus (Fin 2),
      ∀ U ∈ TopologicalSpace.countableBasis (UnitAddTorus (Fin 2)),
        U.Nonempty → ∃ n, catMap^[n] x ∈ U := by
    refine (ae_ball_iff (TopologicalSpace.countable_countableBasis _)).2 fun U hU => ?_
    by_cases hne : U.Nonempty
    swap
    · exact ae_of_all _ fun _ h => absurd h hne
    have hUo := hb.isOpen hU
    set V : Set (UnitAddTorus (Fin 2)) := ⋃ n, catMap^[n] ⁻¹' U with hV
    have hVm : MeasurableSet V :=
      .iUnion fun n => (measurePreserving_catMap.iterate n).measurable hUo.measurableSet
    have hsub : catMap ⁻¹' V ⊆ V := by
      intro x hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
      exact Set.mem_iUnion.2 ⟨n + 1, hn⟩
    rcases ergodic_catMap.ae_empty_or_univ_of_preimage_ae_le hVm.nullMeasurableSet
      (ae_of_all _ fun _ hx => hsub hx) with h0 | h1
    · have hU0 : volume U = 0 :=
        measure_mono_null (Set.subset_iUnion (fun n => catMap^[n] ⁻¹' U) 0) (ae_eq_empty.1 h0)
      exact absurd hU0 (hUo.measure_ne_zero volume hne)
    · filter_upwards [h1.mem_iff] with x hx _
      exact Set.mem_iUnion.1 (hx.2 (Set.mem_univ x))
  filter_upwards [h] with x hx
  refine hb.dense_iff.2 fun U hU hne => ?_
  obtain ⟨n, hn⟩ := hx U hU hne
  exact ⟨_, hn, n, rfl⟩

/-- **Relaxation to equilibrium**: if the initial state has the probability density `ρ₀`, the mean
value of `f` after `n` steps tends to the average `∫ f` over the torus. -/
theorem tendsto_mean_iterate_catMap {ρ₀ f : UnitAddTorus (Fin 2) → ℂ} (hρ : MemLp ρ₀ 2)
    (h1 : ∫ x, ρ₀ x = 1) (hf : MemLp f 2) :
    Tendsto (fun n => ∫ x, f (catMap^[n] x) * ρ₀ x) atTop (𝓝 (∫ x, f x)) := by
  have h := tendsto_integral_comp_iterate_catMap hf hρ
  rwa [h1, mul_one] at h

/-- **The density does not converge**: the density `ρ₀ ∘ A⁻ⁿ` after `n` steps is always as far
from the uniform one, in `L²`, as at the beginning. -/
theorem integral_norm_sq_density_sub_one (ρ₀ : UnitAddTorus (Fin 2) → ℂ) (n : ℕ) :
    ∫ x, ‖ρ₀ (catInv^[n] x) - 1‖ ^ 2 = ∫ x, ‖ρ₀ x - 1‖ ^ 2 := by
  have hinv : MeasurePreserving catInv volume volume :=
    measurePreserving_torusMap (by
      have h : (!![1, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by decide
      rw [h]
      exact isUnit_one)
  let e : UnitAddTorus (Fin 2) ≃ᵐ UnitAddTorus (Fin 2) :=
    { toFun := catInv
      invFun := catMap
      left_inv := catMap_catInv
      right_inv := catInv_catMap
      measurable_toFun := hinv.measurable
      measurable_invFun := measurePreserving_catMap.measurable }
  have he : MeasurePreserving e volume volume := hinv
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterate_succ_apply]
    exact (he.integral_comp e.measurableEmbedding
      fun x => ‖ρ₀ (catInv^[n] x) - 1‖ ^ 2).trans ih

end PhysicsMath.ClassicalMechanics.Chaos
