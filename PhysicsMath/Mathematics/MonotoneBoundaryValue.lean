module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Boundary value problems `u'' = f(u)` with an increasing `f`

Comparison and uniqueness for `u'' = f(u)` with a strictly increasing `f`, on an interval and on a
half line: at a positive maximum of `u - v` the second derivative of the difference would be
positive. Pure mathematics; no physical assumption is used.

## Main results
- `le_add_of_deriv_deriv_eq`: `u - v` does not exceed the larger of its boundary values and `0`
- `eqOn_Icc_of_deriv_deriv_eq`: uniqueness on an interval for given boundary values
- `eqOn_Ici_of_deriv_deriv_eq`: uniqueness on a half line for a given value at the end and a
  given behaviour at infinity
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

variable {f u u' v v' : ℝ → ℝ} {a b M : ℝ}

/-- **Comparison**: if `u'' = f(u)` and `v'' = f(v)` inside `[a, b]`, and `u - v ≤ M` at both
ends with `M ≥ 0`, then `u - v ≤ M` on `[a, b]`. -/
theorem le_add_of_deriv_deriv_eq (hf : StrictMono f) (hu : ContinuousOn u (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (hu1 : ∀ x ∈ Ioo a b, HasDerivAt u (u' x) x)
    (hu2 : ∀ x ∈ Ioo a b, HasDerivAt u' (f (u x)) x)
    (hv1 : ∀ x ∈ Ioo a b, HasDerivAt v (v' x) x)
    (hv2 : ∀ x ∈ Ioo a b, HasDerivAt v' (f (v x)) x) (hM : 0 ≤ M) (ha : u a - v a ≤ M)
    (hb : u b - v b ≤ M) {x : ℝ} (hx : x ∈ Icc a b) : u x - v x ≤ M := by
  set d : ℝ → ℝ := fun x => u x - v x with hd
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ (hu.sub hv)
  refine (hmax hx).trans ?_
  change d c ≤ M
  by_contra hlt
  rw [not_le] at hlt
  have hca : c ≠ a := fun h => (h ▸ hlt).not_ge ha
  have hcb : c ≠ b := fun h => (h ▸ hlt).not_ge hb
  have hco : c ∈ Ioo a b := ⟨lt_of_le_of_ne hc.1 hca.symm, lt_of_le_of_ne hc.2 hcb⟩
  have hnhds : Ioo a b ∈ 𝓝 c := isOpen_Ioo.mem_nhds hco
  have hlocmax : IsLocalMax d c := hmax.isLocalMax (mem_of_superset hnhds Ioo_subset_Icc_self)
  have hd1 : ∀ y ∈ Ioo a b, HasDerivAt d (u' y - v' y) y := fun y hy =>
    (hu1 y hy).sub (hv1 y hy)
  have hderiv : deriv d =ᶠ[𝓝 c] fun y => u' y - v' y := by
    filter_upwards [hnhds] with y hy using (hd1 y hy).deriv
  have h1 : deriv d c = 0 := hlocmax.deriv_eq_zero
  have h2 : deriv (deriv d) c = f (u c) - f (v c) := by
    rw [hderiv.deriv_eq]
    exact ((hu2 c hco).sub (hv2 c hco)).deriv
  have h3 : 0 < deriv (deriv d) c := by
    rw [h2]
    exact sub_pos.2 (hf (sub_pos.1 (hM.trans_lt hlt)))
  have hlocmin : IsLocalMin d c :=
    isLocalMin_of_deriv_deriv_pos h3 h1 (hd1 c hco).continuousAt
  -- a point that is both a maximum and a minimum: the function is constant nearby
  have hconst : d =ᶠ[𝓝 c] fun _ => d c := by
    filter_upwards [hlocmax, hlocmin] with y hy1 hy2 using le_antisymm hy1 hy2
  have h4 : deriv (deriv d) c = 0 := by
    have h5 : deriv d =ᶠ[𝓝 c] fun _ => 0 := by
      refine hconst.deriv.trans (Eventually.of_forall fun y => ?_)
      exact deriv_const y (d c)
    rw [h5.deriv_eq]
    exact deriv_const c 0
  exact h3.ne' h4

/-- **Uniqueness on an interval** for given values at both ends. -/
theorem eqOn_Icc_of_deriv_deriv_eq (hf : StrictMono f) (hu : ContinuousOn u (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (hu1 : ∀ x ∈ Ioo a b, HasDerivAt u (u' x) x)
    (hu2 : ∀ x ∈ Ioo a b, HasDerivAt u' (f (u x)) x)
    (hv1 : ∀ x ∈ Ioo a b, HasDerivAt v (v' x) x)
    (hv2 : ∀ x ∈ Ioo a b, HasDerivAt v' (f (v x)) x) (ha : u a = v a) (hb : u b = v b) :
    EqOn u v (Icc a b) := fun x hx => by
  have h1 := le_add_of_deriv_deriv_eq hf hu hv hu1 hu2 hv1 hv2 le_rfl (sub_eq_zero.2 ha).le
    (sub_eq_zero.2 hb).le hx
  have h2 := le_add_of_deriv_deriv_eq hf hv hu hv1 hv2 hu1 hu2 le_rfl (sub_eq_zero.2 ha.symm).le
    (sub_eq_zero.2 hb.symm).le hx
  linarith

private theorem le_of_deriv_deriv_eq_Ici (hf : StrictMono f) (hu : ContinuousOn u (Ici a))
    (hv : ContinuousOn v (Ici a)) (hu1 : ∀ x ∈ Ioi a, HasDerivAt u (u' x) x)
    (hu2 : ∀ x ∈ Ioi a, HasDerivAt u' (f (u x)) x)
    (hv1 : ∀ x ∈ Ioi a, HasDerivAt v (v' x) x)
    (hv2 : ∀ x ∈ Ioi a, HasDerivAt v' (f (v x)) x) (ha : u a = v a)
    (hlim : Tendsto (fun x => u x - v x) atTop (𝓝 0)) {x : ℝ} (hx : a ≤ x) : u x ≤ v x := by
  refine sub_nonpos.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  obtain ⟨R, hR⟩ := (hlim.eventually_lt_const hε).exists_forall_of_atTop
  set b := max R x
  exact le_add_of_deriv_deriv_eq (b := b) hf (hu.mono Icc_subset_Ici_self)
    (hv.mono Icc_subset_Ici_self) (fun y hy => hu1 y hy.1) (fun y hy => hu2 y hy.1)
    (fun y hy => hv1 y hy.1) (fun y hy => hv2 y hy.1) hε.le
    (by rw [ha, sub_self]; exact hε.le) (hR b (le_max_left _ _)).le ⟨hx, le_max_right _ _⟩

/-- **Uniqueness on a half line**: two solutions with the same value at the end whose difference
tends to zero at infinity are equal. -/
theorem eqOn_Ici_of_deriv_deriv_eq (hf : StrictMono f) (hu : ContinuousOn u (Ici a))
    (hv : ContinuousOn v (Ici a)) (hu1 : ∀ x ∈ Ioi a, HasDerivAt u (u' x) x)
    (hu2 : ∀ x ∈ Ioi a, HasDerivAt u' (f (u x)) x)
    (hv1 : ∀ x ∈ Ioi a, HasDerivAt v (v' x) x)
    (hv2 : ∀ x ∈ Ioi a, HasDerivAt v' (f (v x)) x) (ha : u a = v a)
    (hlim : Tendsto (fun x => u x - v x) atTop (𝓝 0)) : EqOn u v (Ici a) := fun x hx => by
  have hlim' : Tendsto (fun x => v x - u x) atTop (𝓝 0) := by
    have := hlim.neg
    rw [neg_zero] at this
    exact this.congr fun x => neg_sub _ _
  exact le_antisymm (le_of_deriv_deriv_eq_Ici hf hu hv hu1 hu2 hv1 hv2 ha hlim hx)
    (le_of_deriv_deriv_eq_Ici hf hv hu hv1 hv2 hu1 hu2 ha.symm hlim' hx)

end PhysicsMath.Mathematics
