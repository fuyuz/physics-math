module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The Haar probability measure of a compact group, and integrals over finitely many copies

## Main definitions
- `haarProb`: the Haar measure of total mass one
- `haarPi`: the product of copies of `haarProb`, one for every element of a finite set

## Main results
- `haarProb` is invariant under left and right multiplication and under inversion
- `measurePreserving_leftRight`: `U ↦ a U b`, coordinate by coordinate, preserves `haarPi`
- `integral_haarPi_eq_sum`: on a finite group the measure is uniform
- `integral_free_coordinate`: a coordinate that enters only one factor is integrated out
- `integral_update`: one coordinate may be integrated out first
- `integral_mul_of_dependsOn`: functions of disjoint sets of coordinates are independent
-/

@[expose] public section

open MeasureTheory MeasureTheory.Measure TopologicalSpace

namespace PhysicsMath.Mathematics

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- The Haar probability measure of a compact group. -/
noncomputable def haarProb : Measure G := haarMeasure ⊤

instance : IsHaarMeasure (haarProb G) := by unfold haarProb; infer_instance

instance : IsProbabilityMeasure (haarProb G) :=
  ⟨by rw [haarProb, ← PositiveCompacts.coe_top]; exact haarMeasure_self⟩

variable [SecondCountableTopology G]

instance : IsMulRightInvariant (haarProb G) := by
  refine ⟨fun g => ?_⟩
  have h := isMulLeftInvariant_eq_smul (map (· * g) (haarProb G)) (haarProb G)
  have h1 := congrArg (fun μ : Measure G => μ Set.univ) h
  simp only [map_apply (measurable_mul_const g) MeasurableSet.univ, Set.preimage_univ,
    smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
  have hc : haarScalarFactor (map (· * g) (haarProb G)) (haarProb G) = 1 := by
    exact_mod_cast h1.symm
  exact h.trans (by rw [hc, one_smul])

instance : IsInvInvariant (haarProb G) := by
  refine ⟨?_⟩
  have h := isMulLeftInvariant_eq_smul (haarProb G).inv (haarProb G)
  have h1 := congrArg (fun μ : Measure G => μ Set.univ) h
  simp only [Measure.inv_apply, Set.inv_univ, smul_apply, measure_univ, ENNReal.smul_def,
    smul_eq_mul, mul_one] at h1
  have hc : haarScalarFactor (haarProb G).inv (haarProb G) = 1 := by exact_mod_cast h1.symm
  exact h.trans (by rw [hc, one_smul])

/-- The product of Haar probability measures, one for every `i`. -/
noncomputable def haarPi (ι : Type*) [Fintype ι] : Measure (ι → G) :=
  Measure.pi fun _ => haarProb G

variable {ι : Type*} [Fintype ι]

instance : IsProbabilityMeasure (haarPi G ι) := by unfold haarPi; infer_instance

variable {G}

/-- Multiplying every coordinate from both sides by fixed elements preserves the product
measure. -/
theorem measurePreserving_leftRight (a b : ι → G) :
    MeasurePreserving (fun U i => a i * U i * b i) (haarPi G ι) (haarPi G ι) := by
  unfold haarPi
  exact measurePreserving_pi _ _ fun i =>
    (measurePreserving_mul_right (haarProb G) (b i)).comp
      (measurePreserving_mul_left (haarProb G) (a i))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A change of variables `U ↦ a U b` does not change an integral. -/
theorem integral_leftRight (a b : ι → G) (f : (ι → G) → F) :
    ∫ U, f (fun i => a i * U i * b i) ∂haarPi G ι = ∫ U, f U ∂haarPi G ι := by
  have h := measurePreserving_leftRight (G := G) a b
  have he : MeasurableEmbedding fun (U : ι → G) i => a i * U i * b i :=
    (MeasurableEquiv.piCongrRight fun i =>
      (MeasurableEquiv.mulLeft (a i)).trans (MeasurableEquiv.mulRight (b i))).measurableEmbedding
  exact h.integral_comp he f

/-- One coordinate may be integrated out first. -/
theorem integral_update [CompleteSpace F] [DecidableEq ι] (e : ι) {f : (ι → G) → F}
    (hf : Continuous f) :
    ∫ U, f U ∂haarPi G ι
      = ∫ U, ∫ x, f (Function.update U e x) ∂haarProb G ∂haarPi G ι := by
  have hshift : ∀ x : G, ∫ U, f U ∂haarPi G ι
      = ∫ U, f (Function.update U e (x * U e)) ∂haarPi G ι := fun x => by
    rw [← integral_leftRight (Pi.mulSingle e x) 1 f]
    refine integral_congr_ae (ae_of_all _ fun U => congrArg f (funext fun i => ?_))
    rcases eq_or_ne i e with rfl | h <;> simp [*]
  have hcont : Continuous fun p : G × (ι → G) => f (Function.update p.2 e (p.1 * p.2 e)) := by
    fun_prop
  calc ∫ U, f U ∂haarPi G ι
      = ∫ x, ∫ U, f (Function.update U e (x * U e)) ∂haarPi G ι ∂haarProb G := by
        rw [integral_congr_ae (ae_of_all _ fun x => (hshift x).symm), integral_const,
          probReal_univ, one_smul]
    _ = ∫ U, ∫ x, f (Function.update U e (x * U e)) ∂haarProb G ∂haarPi G ι :=
        integral_integral_swap
          (hcont.integrable_of_hasCompactSupport (.of_compactSpace _))
    _ = _ := integral_congr_ae (ae_of_all _ fun U =>
        integral_mul_right_eq_self (fun y => f (Function.update U e y)) (U e))

omit [SecondCountableTopology G] in
/-- **Independence**: functions of disjoint sets of coordinates are independent. -/
theorem integral_mul_of_dependsOn (p : ι → Prop) [DecidablePred p] {f g : (ι → G) → ℂ}
    (hf : ∀ U V, (∀ i, p i → U i = V i) → f U = f V)
    (hg : ∀ U V, (∀ i, ¬p i → U i = V i) → g U = g V) :
    ∫ U, f U * g U ∂haarPi G ι = (∫ U, f U ∂haarPi G ι) * ∫ U, g U ∂haarPi G ι := by
  have h := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => haarProb G) p
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => G) p with he
  have hsplit : ∀ k : (ι → G) → ℂ, ∫ U, k U ∂haarPi G ι
      = ∫ z, k (e.symm z) ∂(Measure.pi (fun _ : Subtype p => haarProb G)).prod
          (Measure.pi (fun _ : {i // ¬p i} => haarProb G)) := fun k =>
    ((h.symm e).integral_comp e.symm.measurableEmbedding k).symm
  set f' : (Subtype p → G) → ℂ := fun a => f (e.symm (a, 1)) with hf'
  set g' : ({i // ¬p i} → G) → ℂ := fun b => g (e.symm (1, b)) with hg'
  have h1 : ∀ z, f (e.symm z) = f' z.1 := fun z => hf _ _ fun i hi => by
    simp [he, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hi]
  have h2 : ∀ z, g (e.symm z) = g' z.2 := fun z => hg _ _ fun i hi => by
    simp [he, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hi]
  rw [hsplit, hsplit f, hsplit g]
  simp only [h1, h2]
  rw [integral_prod_mul, integral_fun_fst, integral_fun_snd]
  simp

/-- On a finite group the product of the Haar probability measures is the uniform
distribution. -/
theorem integral_haarPi_eq_sum [Fintype G] [DiscreteTopology G] [CompleteSpace F]
    (f : (ι → G) → F) [DecidableEq ι] :
    ∫ U, f U ∂haarPi G ι = (Fintype.card (ι → G) : ℝ)⁻¹ • ∑ U, f U := by
  have hf : ∀ k : (ι → G) → F, Integrable k (haarPi G ι) := fun k =>
    (continuous_of_discreteTopology (f := k)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hshift : ∀ g : ι → G, ∫ U, f (g * U) ∂haarPi G ι = ∫ U, f U ∂haarPi G ι := fun g => by
    rw [← integral_leftRight g 1 f]
    exact integral_congr_ae (ae_of_all _ fun U => congrArg f (funext fun i => (mul_one _).symm))
  have hsum : ∀ U : ι → G, ∑ g : ι → G, f (g * U) = ∑ g, f g := fun U =>
    Equiv.sum_comp (Equiv.mulRight U) f
  have h : (Fintype.card (ι → G) : ℝ) • ∫ U, f U ∂haarPi G ι = ∑ U, f U := by
    rw [Nat.cast_smul_eq_nsmul, ← Finset.card_univ, ← Finset.sum_const,
      ← Finset.sum_congr rfl fun g _ => hshift g, ← integral_finsetSum _ fun g _ => hf _]
    simp only [hsum, integral_const, probReal_univ, one_smul]
  rw [← h, inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- If `α U_e⁻¹ γ` contains the coordinate `U_e` once and `α`, `γ` and `F` do not depend on it,
then it is distributed like a single Haar element, independently of `F`. -/
theorem integral_free_coordinate (e : E) {F : (E → G) → ℂ} (hF : Continuous F)
    (hFe : ∀ U x, F (Function.update U e x) = F U) {α γ : (E → G) → G} (hα : Continuous α)
    (hγ : Continuous γ) (hαe : ∀ U x, α (Function.update U e x) = α U)
    (hγe : ∀ U x, γ (Function.update U e x) = γ U) {Φ : (E → G) → G → ℂ}
    (hΦ : Continuous fun p : (E → G) × G => Φ p.1 p.2)
    (hΦe : ∀ U x, Φ (Function.update U e x) = Φ U) :
    ∫ U, F U * Φ U (α U * (U e)⁻¹ * γ U) ∂haarPi G E
      = ∫ U, F U * ∫ g, Φ U g ∂haarProb G ∂haarPi G E := by
  have hP : Continuous fun U : E → G => α U * (U e)⁻¹ * γ U := by fun_prop
  rw [integral_update e (f := fun U => F U * Φ U (α U * (U e)⁻¹ * γ U))
    (hF.mul (hΦ.comp (continuous_id.prodMk hP)))]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [hFe, hαe, hγe, hΦe, Function.update_self]
  rw [integral_const_mul,
    integral_inv_eq_self (fun x => Φ U (α U * x * γ U)) (haarProb G)]
  simp only [mul_assoc]
  rw [integral_mul_right_eq_self (fun x => Φ U (α U * x)) (γ U),
    integral_mul_left_eq_self (Φ U) (α U)]

/-! ### Finite sums -/

/-- The sum of a function that only depends on some of the coordinates. -/
theorem sum_comp_injective {E E' M : Type*} [Fintype E] [Fintype E'] [DecidableEq E]
    [DecidableEq E'] [Fintype M] [Nonempty M] {f : E → E'} (hf : Function.Injective f) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ F : (E → M) → ℝ, ∑ U : E' → M, F (U ∘ f) = c * ∑ U, F U := by
  classical
  set p : E' → Prop := fun e => e ∈ Set.range f with hp
  set g : E ≃ Subtype p := Equiv.ofInjective f hf
  refine ⟨Fintype.card ({e // ¬p e} → M), Nat.cast_ne_zero.mpr Fintype.card_ne_zero,
    fun F => ?_⟩
  set h : (E' → M) ≃ (E → M) × ({e // ¬p e} → M) :=
    (Equiv.piEquivPiSubtypeProd p fun _ => M).trans
      ((g.symm.arrowCongr (Equiv.refl _)).prodCongr (Equiv.refl _)) with hh
  have hcomp : ∀ U : E' → M, U ∘ f = (h U).1 := fun U => rfl
  simp only [hcomp]
  rw [Equiv.sum_comp h fun z => F z.1, Fintype.sum_prod_type]
  simp [Finset.mul_sum]

end PhysicsMath.Mathematics
