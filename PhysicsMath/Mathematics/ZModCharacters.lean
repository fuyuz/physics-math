module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Characters of `ZMod N` and the reduction to a divisor

The value of the standard character as a phase, and the reduction to a divisor.

The reduction `ZMod N → ZMod r` for `r ∣ N`: its kernel has `N/r` elements, and the sum of the
characters `d ↦ e^(2πidy/N)` over the kernel is `N/r` if `r y = 0` and zero otherwise. Pure
algebra; no physical assumption is used.

## Main results
- `stdAddChar_eq_exp`: the character `m ↦ e^(2πim/N)`
- `card_ker_castHom`
- `forall_stdAddChar_eq_one_iff`
- `sum_stdAddChar_castHom`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

variable {N r : ℕ} [NeZero N]

/-- The standard character of `ZMod N` at `m` is the phase `e^{ik}` with `k = 2πm/N`. -/
theorem stdAddChar_eq_exp (m : ZMod N) :
    ZMod.stdAddChar m = Complex.exp ((2 * Real.pi * m.val / N : ℝ) * Complex.I) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  congr 1
  push_cast
  ring

/-- The kernel of the reduction `ZMod N → ZMod r` has `N/r` elements. -/
theorem card_ker_castHom (hr : r ∣ N) :
    Nat.card (ZMod.castHom hr (ZMod r)).toAddMonoidHom.ker = N / r := by
  have hr0 : r ≠ 0 := fun h => NeZero.ne N (Nat.eq_zero_of_zero_dvd (h ▸ hr))
  have : NeZero r := ⟨hr0⟩
  set g := (ZMod.castHom hr (ZMod r)).toAddMonoidHom with hg
  have h := g.ker.card_mul_index
  rw [AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top_of_surjective g (ZMod.castHom_surjective hr),
    AddSubgroup.card_top, Nat.card_zmod, Nat.card_zmod] at h
  exact (Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hr0) h.symm).symm

/-- The character `d ↦ e^(2πidy/N)` is trivial on the multiples of `r` exactly if `r y = 0`. -/
theorem forall_stdAddChar_eq_one_iff (hr : r ∣ N) (y : ZMod N) :
    (∀ d : ZMod N, ZMod.castHom hr (ZMod r) d = 0 → ZMod.stdAddChar (d * y) = 1)
      ↔ (r : ZMod N) * y = 0 := by
  have : NeZero r := ⟨fun h => NeZero.ne N (Nat.eq_zero_of_zero_dvd (h ▸ hr))⟩
  constructor
  · intro h
    refine ZMod.injective_stdAddChar ?_
    rw [h r (by rw [map_natCast, ZMod.natCast_self]), AddChar.map_zero_eq_one]
  · intro h d hd
    have hdvd : r ∣ d.val := by
      rwa [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom hr (ZMod r)),
        ZMod.natCast_zmod_val]
    obtain ⟨c, hc⟩ := hdvd
    have hd' : d = r * c := by rw [← ZMod.natCast_zmod_val d, hc, Nat.cast_mul]
    rw [hd', mul_right_comm, h, zero_mul, AddChar.map_zero_eq_one]

/-- The sum of the characters over the multiples of `r`. -/
theorem sum_stdAddChar_castHom (hr : r ∣ N) (y : ZMod N) :
    (∑ d, if ZMod.castHom hr (ZMod r) d = 0 then ZMod.stdAddChar (d * y) else 0)
      = if (r : ZMod N) * y = 0 then ((N / r : ℕ) : ℂ) else 0 := by
  classical
  set K := (ZMod.castHom hr (ZMod r)).toAddMonoidHom.ker with hK
  set χ : AddChar K ℂ := ZMod.stdAddChar.compAddMonoidHom
    ((AddMonoidHom.mulRight y).comp K.subtype) with hχ
  have h0 : χ = 0 ↔ (r : ZMod N) * y = 0 := by
    rw [← forall_stdAddChar_eq_one_iff hr y, AddChar.eq_zero_iff]
    exact ⟨fun h d hd => h ⟨d, hd⟩, fun h d => h d.1 d.2⟩
  have hsum : (∑ d, if ZMod.castHom hr (ZMod r) d = 0 then ZMod.stdAddChar (d * y) else 0)
      = ∑ d : K, χ d := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _
      (fun d => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ d))) _
  have hc : Nat.card K = N / r := card_ker_castHom hr
  rw [hsum, AddChar.sum_eq_ite, ← Nat.card_eq_fintype_card, hc]
  exact if_congr h0 rfl rfl

end PhysicsMath.Mathematics
