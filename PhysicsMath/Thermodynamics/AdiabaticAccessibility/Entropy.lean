module

public import PhysicsMath.Mathematics.OrderedFunctional
public import PhysicsMath.Thermodynamics.AdiabaticAccessibility.Cancellation

/-!
# Existence and uniqueness of entropy

The postulates hold exactly if there is an entropy: a number `S γ` for each state of one unit, such
that a compound state is accessible from another one with the same amounts exactly if the total
entropy does not decrease. The entropy is unique up to `S ↦ a S + b (kind)`: one positive factor for
all kinds, which is the choice of the unit of temperature, and one constant for each kind.

By the cancellation law, whether `X ≺ Y` depends only on the difference `Y - X`. These differences
form a total Archimedean cone in the vector space of changes that conserve matter, so they are where
a linear functional is nonnegative.

## Not covered
The comparison property is assumed, not derived from properties of simple systems (§3–5 of the
paper). Temperature, and mixing or chemical reactions between kinds, are not treated.

## Main results
- `exists_isEntropy`: existence of entropy
- `isAdiabatic_entropyOrder`, `hasComparison_entropyOrder`: the converse, which also shows that the
  postulates are consistent
- `isAdiabatic_and_hasComparison_iff`: the postulates hold if and only if there is an entropy
- `IsEntropy.unique`: uniqueness up to an affine change with one common factor
- `IsEntropy.affine`: every such change gives an entropy again

## References
- E. H. Lieb, J. Yngvason, *The physics and mathematics of the second law of thermodynamics*, Phys.
  Rep. 310 (1999) 1, Theorems 2.2 and 2.5
-/

@[expose] public section

open Filter
open scoped NNReal Topology

namespace PhysicsMath.Thermodynamics.AdiabaticAccessibility

variable {Γ ι : Type*} {kind : Γ → ι} {R : (Γ →₀ ℝ≥0) → (Γ →₀ ℝ≥0) → Prop}

/-! ### Changes that conserve matter -/

/-- The changes of compound states that leave the amount of every kind unchanged. -/
noncomputable def balanced (kind : Γ → ι) : Submodule ℝ (Γ →₀ ℝ) :=
  LinearMap.ker (Finsupp.lmapDomain ℝ ℝ kind)

/-- The part of a change that is added. -/
noncomputable def gain (v : Γ →₀ ℝ) : Γ →₀ ℝ≥0 :=
  v.mapRange Real.toNNReal Real.toNNReal_zero

theorem toVec_gain_sub (v : Γ →₀ ℝ) : toVec (gain v) - toVec (gain (-v)) = v := by
  ext γ
  simp [gain, Real.coe_toNNReal', max_zero_sub_max_neg_zero_eq_self]

theorem toVec_sub_mem_balanced_iff (X Y : Γ →₀ ℝ≥0) :
    toVec Y - toVec X ∈ balanced kind ↔ amounts kind X = amounts kind Y := by
  rw [balanced, LinearMap.mem_ker, map_sub, sub_eq_zero]
  simp only [Finsupp.lmapDomain_apply, mapDomain_toVec]
  exact ⟨fun h => (toVec_injective h).symm, fun h => by rw [h]⟩

theorem amounts_gain {v : Γ →₀ ℝ} (hv : v ∈ balanced kind) :
    amounts kind (gain (-v)) = amounts kind (gain v) := by
  rw [← toVec_sub_mem_balanced_iff, toVec_gain_sub]
  exact hv

/-- With cancellation, whether `Y` is accessible from `X` depends only on the difference. -/
theorem IsAdiabatic.congr_sub (h : IsAdiabatic kind R) (refl : ∀ X, R X X)
    {X Y X' Y' : Γ →₀ ℝ≥0} (hd : toVec Y - toVec X = toVec Y' - toVec X') (hXY : R X Y) :
    R X' Y' := by
  have hsum : Y + X' = Y' + X := by
    apply toVec_injective
    rw [map_add, map_add]
    exact sub_eq_sub_iff_add_eq_add.mp hd
  refine h.cancel refl (Z := X) ?_
  have := h.consistent _ _ _ _ hXY (refl X')
  rwa [add_comm X X', hsum] at this

/-! ### Existence -/

/-- **Existence of entropy**: adiabatic accessibility with the comparison property is represented by
an entropy. -/
theorem exists_isEntropy (h : IsAdiabatic kind R) (hc : HasComparison kind R) :
    ∃ S : Γ → ℝ, IsEntropy kind R S := by
  have refl := hc.refl
  -- A change is possible if it is the difference of an accessible pair.
  set C : Set (balanced kind) := {v | R (gain (-v.1)) (gain v.1)}
  have mem : ∀ (v : balanced kind) (X Y : Γ →₀ ℝ≥0), toVec Y - toVec X = v.1 →
      (v ∈ C ↔ R X Y) := by
    intro v X Y hXY
    constructor
    · exact h.congr_sub refl (by rw [toVec_gain_sub, hXY])
    · exact h.congr_sub refl (by rw [toVec_gain_sub, hXY])
  have add_mem : ∀ v ∈ C, ∀ w ∈ C, v + w ∈ C := by
    intro v hv w hw
    refine (mem (v + w) _ _ ?_).mpr (h.consistent _ _ _ _ hv hw)
    rw [map_add, map_add, add_sub_add_comm, toVec_gain_sub, toVec_gain_sub]
    rfl
  have smul_mem : ∀ c : ℝ, 0 ≤ c → ∀ v ∈ C, c • v ∈ C := by
    intro c hc0 v hv
    rcases hc0.eq_or_lt with rfl | hpos
    · exact (mem _ 0 0 (by simp)).mpr (refl 0)
    · refine (mem _ _ _ ?_).mpr
        (h.scalable _ _ c.toNNReal (Real.toNNReal_pos.mpr hpos) hv)
      rw [toVec_smul, toVec_smul, ← smul_sub, toVec_gain_sub, Real.coe_toNNReal c hc0]
      rfl
  have total : ∀ v, v ∈ C ∨ -v ∈ C := by
    intro v
    refine (hc _ _ (amounts_gain v.2)).imp id fun hv => (mem (-v) _ _ ?_).mpr hv
    rw [← neg_sub, toVec_gain_sub]
    rfl
  have closed : ∀ v w : balanced kind, (∀ ε : ℝ, 0 < ε → v + ε • w ∈ C) → v ∈ C := by
    intro v w hvw
    refine h.stable _ _ (gain (-w.1)) (gain w.1) (fun n => 1 / (n + 1)) (fun n => by positivity)
      tendsto_one_div_add_atTop_nhds_zero_nat fun n => ?_
    set ε : ℝ≥0 := 1 / (n + 1)
    have hε : (0 : ℝ) < ε := by
      have : (0 : ℝ≥0) < ε := by positivity
      exact_mod_cast this
    refine (mem (v + (ε : ℝ) • w) _ _ ?_).mp (hvw _ hε)
    rw [map_add, map_add, add_sub_add_comm, toVec_smul, toVec_smul, ← smul_sub, toVec_gain_sub,
      toVec_gain_sub]
    rfl
  obtain ⟨f, hf⟩ :=
    PhysicsMath.Mathematics.exists_linearMap_nonneg_iff C add_mem smul_mem total closed
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f
  set S : Γ → ℝ := fun γ => g (Finsupp.single γ 1)
  have hS : Finsupp.linearCombination ℝ S = g := by
    refine Finsupp.lhom_ext fun γ c => ?_
    rw [Finsupp.linearCombination_single]
    change c • g (Finsupp.single γ 1) = g (Finsupp.single γ c)
    rw [← map_smul, Finsupp.smul_single_one]
  refine ⟨S, fun X Y hXY => ?_⟩
  set v : balanced kind := ⟨toVec Y - toVec X, (toVec_sub_mem_balanced_iff X Y).mpr hXY⟩
  have hfv : f v = entropy S Y - entropy S X := by
    rw [← hg, LinearMap.comp_apply, entropy, entropy, hS, ← map_sub]
    rfl
  rw [← mem v X Y rfl, hf, hfv, sub_nonneg]

/-! ### The converse -/

/-- The relation given by any entropy satisfies all postulates apart from comparison. -/
theorem isAdiabatic_entropyOrder (kind : Γ → ι) (S : Γ → ℝ) :
    IsAdiabatic kind (entropyOrder kind S) where
  conserving _ _ h := h.1
  transitive _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
  consistent _ _ _ _ h h' :=
    ⟨by rw [amounts_add, amounts_add, h.1, h'.1],
      by rw [entropy_add, entropy_add]; exact add_le_add h.2 h'.2⟩
  scalable _ _ t _ h :=
    ⟨by rw [amounts_smul, amounts_smul, h.1],
      by rw [entropy_smul, entropy_smul]; exact mul_le_mul_of_nonneg_left h.2 t.2⟩
  stable X Y Z₀ Z₁ ε _ hε h := by
    have hε' : Tendsto (fun n => (ε n : ℝ)) atTop (𝓝 0) := by
      simpa using NNReal.tendsto_coe.mpr hε
    have lim : ∀ a b : ℝ, Tendsto (fun n => a + (ε n : ℝ) * b) atTop (𝓝 a) := by
      intro a b
      simpa using (hε'.mul_const b).const_add a
    refine ⟨?_, ?_⟩
    · apply toVec_injective
      ext k
      refine tendsto_nhds_unique (lim _ (toVec (amounts kind Z₀) k)) ?_
      have : (fun n => toVec (amounts kind X) k + (ε n : ℝ) * toVec (amounts kind Z₀) k)
          = fun n => toVec (amounts kind Y) k + (ε n : ℝ) * toVec (amounts kind Z₁) k := by
        funext n
        have := congrArg (fun W => (W k : ℝ)) (h n).1
        simpa [amounts_add, amounts_smul] using this
      rw [this]
      exact lim _ _
    · refine le_of_tendsto_of_tendsto' (lim _ (entropy S Z₀)) (lim _ (entropy S Z₁)) fun n => ?_
      simpa only [entropy_add, entropy_smul] using (h n).2

/-- The relation given by any entropy has the comparison property. -/
theorem hasComparison_entropyOrder (kind : Γ → ι) (S : Γ → ℝ) :
    HasComparison kind (entropyOrder kind S) :=
  fun X Y h => (le_total (entropy S X) (entropy S Y)).imp (fun hS => ⟨h, hS⟩)
    fun hS => ⟨h.symm, hS⟩

/-- A relation that conserves matter and has the entropy `S` is the one given by `S`. -/
theorem IsEntropy.eq_entropyOrder {S : Γ → ℝ} (hS : IsEntropy kind R S)
    (hc : IsConserving kind R) : R = entropyOrder kind S := by
  funext X Y
  exact propext ⟨fun h => ⟨hc X Y h, (hS X Y (hc X Y h)).mp h⟩,
    fun h => (hS X Y h.1).mpr h.2⟩

/-- **The postulates hold if and only if there is an entropy.** -/
theorem isAdiabatic_and_hasComparison_iff :
    IsAdiabatic kind R ∧ HasComparison kind R ↔ ∃ S : Γ → ℝ, R = entropyOrder kind S := by
  constructor
  · rintro ⟨h, hc⟩
    obtain ⟨S, hS⟩ := exists_isEntropy h hc
    exact ⟨S, hS.eq_entropyOrder h.conserving⟩
  · rintro ⟨S, rfl⟩
    exact ⟨isAdiabatic_entropyOrder kind S, hasComparison_entropyOrder kind S⟩

/-! ### Uniqueness -/

/-- A change of the unit (`a > 0`) and of the zero of each kind (`b`) gives an entropy again. -/
theorem IsEntropy.affine {S : Γ → ℝ} (hS : IsEntropy kind R S) {a : ℝ} (ha : 0 < a)
    (b : ι → ℝ) : IsEntropy kind R (fun γ => a * S γ + b (kind γ)) := by
  have key : ∀ X : Γ →₀ ℝ≥0, entropy (fun γ => a * S γ + b (kind γ)) X
      = a * entropy S X + entropy b (amounts kind X) := by
    intro X
    have : (fun γ => a * S γ + b (kind γ)) = a • S + b ∘ kind := rfl
    rw [entropy, entropy, entropy, ← mapDomain_toVec, Finsupp.linearCombination_mapDomain, this]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Function.comp_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
      mul_left_comm]
  intro X Y h
  rw [hS X Y h, key, key, h, add_le_add_iff_right, mul_le_mul_iff_right₀ ha]

/-- **Uniqueness of entropy**: two entropies differ by one positive factor, the same for all kinds,
and by a constant for each kind. -/
theorem IsEntropy.unique {S S' : Γ → ℝ} (hS : IsEntropy kind R S) (hS' : IsEntropy kind R S') :
    ∃ a : ℝ, ∃ b : ι → ℝ, 0 < a ∧ ∀ γ, S' γ = a * S γ + b (kind γ) := by
  set f := (Finsupp.linearCombination ℝ S).comp (balanced kind).subtype with hf
  set f' := (Finsupp.linearCombination ℝ S').comp (balanced kind).subtype with hf'
  have same : ∀ v, 0 ≤ f v ↔ 0 ≤ f' v := by
    intro v
    have hv := amounts_gain v.2
    have key : ∀ T : Γ → ℝ, Finsupp.linearCombination ℝ T v.1
        = entropy T (gain v.1) - entropy T (gain (-v.1)) := by
      intro T
      rw [entropy, entropy, ← map_sub, toVec_gain_sub]
    rw [hf, hf', LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply, key, key,
      sub_nonneg, sub_nonneg, ← hS _ _ hv, ← hS' _ _ hv]
  obtain ⟨a, ha, hfa⟩ := PhysicsMath.Mathematics.exists_pos_smul_of_nonneg_iff (V := balanced kind)
    f f' same
  have const : ∀ γ δ, kind γ = kind δ → S' γ - a * S γ = S' δ - a * S δ := by
    intro γ δ hk
    have hmem : Finsupp.single γ (1 : ℝ) - Finsupp.single δ 1 ∈ balanced kind := by
      rw [balanced, LinearMap.mem_ker, map_sub, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, Finsupp.mapDomain_single, hk, sub_self]
    have := hfa ⟨_, hmem⟩
    simp [hf, hf', map_sub, Finsupp.linearCombination_single] at this
    linarith
  classical
  refine ⟨a, fun k => if hk : ∃ γ, kind γ = k then S' hk.choose - a * S hk.choose else 0, ha,
    fun γ => ?_⟩
  have hk : ∃ δ, kind δ = kind γ := ⟨γ, rfl⟩
  simp only [dite_eq_left hk]
  have := const γ hk.choose hk.choose_spec.symm
  linarith

end PhysicsMath.Thermodynamics.AdiabaticAccessibility
