module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Almost all finite families of numbers have no degenerate differences

The vectors `E : ι → ℝ` with `E a = E b` for some `a ≠ b`, or `E a - E b = E c - E e` for two
different pairs of different indices, lie on finitely many hyperplanes, so they form a set of
Lebesgue measure zero. Pure mathematics; no physical assumption is used.

## Main results
- `ae_injective_and_sub_ne_sub`
-/

@[expose] public section

open MeasureTheory

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι]

/-- A nonzero linear functional vanishes almost nowhere. -/
theorem ae_linearMap_ne_zero (f : (ι → ℝ) →ₗ[ℝ] ℝ) (hf : f ≠ 0) :
    ∀ᵐ x : ι → ℝ, f x ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  exact Measure.addHaar_submodule volume (LinearMap.ker f)
    (fun h => hf (LinearMap.ker_eq_top.mp h))

/-- **Degenerate values and differences are exceptional**: for almost all `E : ι → ℝ` the values
are different, and `E a - E b = E c - E e` with `a ≠ b` only if `a = c` and `b = e`. -/
theorem ae_injective_and_sub_ne_sub :
    ∀ᵐ E : ι → ℝ, Function.Injective E ∧
      ∀ a b c e, a ≠ b → E a - E b = E c - E e → a = c ∧ b = e := by
  classical
  set π : ι → (ι → ℝ) →ₗ[ℝ] ℝ := fun k => LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k
    with hπ
  have h1 : ∀ᵐ E : ι → ℝ, ∀ a b : ι, a ≠ b → E a ≠ E b := by
    simp only [ae_all_iff]
    intro a b hab
    have hf : π a - π b ≠ 0 := fun h => by
      have := congrArg (fun g : (ι → ℝ) →ₗ[ℝ] ℝ => g (Pi.single a 1)) h
      simp [hπ, hab.symm] at this
    filter_upwards [ae_linearMap_ne_zero _ hf] with E hE
    simpa [hπ, sub_eq_zero] using hE
  have h2 : ∀ᵐ E : ι → ℝ, ∀ a b c e : ι, a ≠ b → ¬ (a = c ∧ b = e) →
      E a - E b ≠ E c - E e := by
    simp only [ae_all_iff]
    intro a b c e hab hne
    have hf : π a - π b - (π c - π e) ≠ 0 := fun h => by
      have ha := congrArg (fun g : (ι → ℝ) →ₗ[ℝ] ℝ => g (Pi.single a 1)) h
      have hb := congrArg (fun g : (ι → ℝ) →ₗ[ℝ] ℝ => g (Pi.single b 1)) h
      simp [hπ, Pi.single_apply, hab, hab.symm] at ha hb
      have hac : a = c := by
        by_contra hac
        rw [ite_eq_right (Ne.symm hac)] at ha
        split_ifs at ha <;> norm_num at ha
      have hbe : b = e := by
        by_contra hbe
        rw [ite_eq_right (Ne.symm hbe)] at hb
        split_ifs at hb <;> norm_num at hb
      exact hne ⟨hac, hbe⟩
    filter_upwards [ae_linearMap_ne_zero _ hf] with E hE h
    exact hE (by simp [hπ, h])
  filter_upwards [h1, h2] with E hE1 hE2
  refine ⟨fun a b h => by_contra fun hab => hE1 a b hab h, fun a b c e hab h => ?_⟩
  by_contra hne
  exact hE2 a b c e hab hne h

end PhysicsMath.Mathematics
