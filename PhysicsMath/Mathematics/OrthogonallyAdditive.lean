module

public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.RealVectorSpace
public import PhysicsMath.Mathematics.Radius

/-!
# Continuous orthogonally additive functions

A continuous function `ψ` on `Fin d → ℝ`, `d ≥ 2`, with `ψ(a + b) = ψ a + ψ b` whenever `a` and `b`
are orthogonal, is `ψ v = b·v + c |v|²`. Pure mathematics; no physical assumption is used.

## Main results
- `eq_mul_of_add_of_nonneg`: Cauchy's functional equation on `[0, ∞)`
- `eq_dotProduct_add_radiusSq_of_orthogonally_additive`

## References
- G. Sundaresan, *Orthogonality and nonlinear functionals on Banach spaces*,
  Proc. Amer. Math. Soc. **34** (1972) 187
-/

@[expose] public section

namespace PhysicsMath.Mathematics

/-- **Cauchy's functional equation** on `[0, ∞)`: a continuous function with
`f (s + t) = f s + f t` for `s, t ≥ 0` is linear there. -/
theorem eq_mul_of_add_of_nonneg {f : ℝ → ℝ} (hf : Continuous f)
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → f (s + t) = f s + f t) {s : ℝ} (hs : 0 ≤ s) :
    f s = s * f 1 := by
  have h0 : f 0 = 0 := by
    have h := hadd 0 0 le_rfl le_rfl
    rw [add_zero] at h
    linarith
  -- the odd extension is additive on all of `ℝ`
  let F : ℝ → ℝ := fun x => f (max x 0) - f (max (-x) 0)
  have hF : ∀ x y, F (x + y) = F x + F y := by
    intro x y
    have hsum : max (x + y) 0 + (max (-x) 0 + max (-y) 0)
        = max (-(x + y)) 0 + (max x 0 + max y 0) := by
      have h : ∀ z : ℝ, max z 0 - max (-z) 0 = z := fun z => by
        rcases le_total z 0 with hz | hz
        · rw [max_eq_right hz, max_eq_left (neg_nonneg.2 hz)]; ring
        · rw [max_eq_left hz, max_eq_right (neg_nonpos.2 hz)]; ring
      linarith [h x, h y, h (x + y)]
    have h := congrArg f hsum
    have hp : ∀ z : ℝ, 0 ≤ max z 0 := fun z => le_max_right _ _
    rw [hadd _ _ (hp _) (add_nonneg (hp _) (hp _)), hadd _ _ (hp _) (hp _),
      hadd _ _ (hp _) (add_nonneg (hp _) (hp _)), hadd _ _ (hp _) (hp _)] at h
    simp only [F]
    linarith
  have hFc : Continuous F := by
    refine (hf.comp ?_).sub (hf.comp ?_) <;> fun_prop
  have hlin := map_real_smul (AddMonoidHom.mk' F hF) hFc s 1
  have h1 : ∀ x : ℝ, 0 ≤ x → F x = f x := fun x hx => by
    simp [F, max_eq_left hx, max_eq_right (neg_nonpos.2 hx), h0]
  simp only [AddMonoidHom.mk'_apply, smul_eq_mul, mul_one] at hlin
  rwa [h1 s hs, h1 1 zero_le_one] at hlin

variable {d : ℕ}

private theorem continuous_pi_single (i : Fin d) :
    Continuous fun t : ℝ => (Pi.single i t : Fin d → ℝ) :=
  (continuous_const (y := (0 : Fin d → ℝ))).update i continuous_id

private theorem radiusSq_eq_self_dotProduct (v : Fin d → ℝ) : radiusSq v = v ⬝ᵥ v := by
  simp [radiusSq, dotProduct, sq]

/-- A continuous **orthogonally additive** function in dimension at least two is a linear function
plus a multiple of `|v|²`. -/
theorem eq_dotProduct_add_radiusSq_of_orthogonally_additive [Nontrivial (Fin d)]
    {ψ : (Fin d → ℝ) → ℝ} (hψ : Continuous ψ)
    (hadd : ∀ a b : Fin d → ℝ, a ⬝ᵥ b = 0 → ψ (a + b) = ψ a + ψ b) :
    ∃ (b : Fin d → ℝ) (c : ℝ), ∀ v, ψ v = b ⬝ᵥ v + c * radiusSq v := by
  -- the odd and the even part
  obtain ⟨O, hO⟩ : ∃ O : (Fin d → ℝ) → ℝ, O = fun v => (ψ v - ψ (-v)) / 2 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : (Fin d → ℝ) → ℝ, E = fun v => (ψ v + ψ (-v)) / 2 := ⟨_, rfl⟩
  have hneg : ∀ a b : Fin d → ℝ, a ⬝ᵥ b = 0 → ψ (-(a + b)) = ψ (-a) + ψ (-b) := by
    intro a b h
    rw [neg_add]
    exact hadd _ _ (by rwa [neg_dotProduct_neg])
  have hOadd : ∀ a b : Fin d → ℝ, a ⬝ᵥ b = 0 → O (a + b) = O a + O b := fun a b h => by
    simp only [hO, hadd a b h, hneg a b h]; ring
  have hEadd : ∀ a b : Fin d → ℝ, a ⬝ᵥ b = 0 → E (a + b) = E a + E b := fun a b h => by
    simp only [hE, hadd a b h, hneg a b h]; ring
  have hOodd : ∀ v, O (-v) = -O v := fun v => by simp only [hO, neg_neg]; ring
  have hEeven : ∀ v, E (-v) = E v := fun v => by simp only [hE, neg_neg]; ring
  have hOc : Continuous O := by rw [hO]; fun_prop
  have hEc : Continuous E := by rw [hE]; fun_prop
  have hψOE : ∀ v, ψ v = O v + E v := fun v => by simp only [hO, hE]; ring
  have horth : ∀ (i j : Fin d) (s t : ℝ), i ≠ j →
      (Pi.single i s : Fin d → ℝ) ⬝ᵥ Pi.single j t = 0 := fun i j s t h => by
    simp [h]
  -- the odd part is linear along every axis
  have haxis : ∀ (i : Fin d) (t : ℝ), O (Pi.single i t) = t * O (Pi.single i 1) := by
    intro i
    obtain ⟨j, hj⟩ := exists_ne i
    have hcont : Continuous fun t : ℝ => O (Pi.single i t) := hOc.comp (continuous_pi_single i)
    have h : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
        O (Pi.single i (s + t)) = O (Pi.single i s) + O (Pi.single i t) := by
      intro s t hs ht
      set r := √(s * t) with hr
      have hr2 : r * r = s * t := Real.mul_self_sqrt (mul_nonneg hs ht)
      set a : Fin d → ℝ := Pi.single i s + Pi.single j r with ha
      set b : Fin d → ℝ := Pi.single i t + -Pi.single j r with hb
      have hab : a ⬝ᵥ b = 0 := by
        simp only [ha, hb, add_dotProduct, dotProduct_add, dotProduct_neg, single_dotProduct,
          Pi.single_eq_same, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj.symm, mul_zero,
          add_zero, zero_add]
        linear_combination -hr2
      have hsum : a + b = Pi.single i (s + t) := by
        rw [ha, hb, Pi.single_add]; abel
      rw [← hsum, hOadd a b hab, ha, hb, hOadd _ _ (horth i j s r hj.symm),
        hOadd _ _ (by rw [dotProduct_neg, horth i j t r hj.symm, neg_zero]), hOodd]
      ring
    intro t
    rcases le_total 0 t with ht | ht
    · exact eq_mul_of_add_of_nonneg hcont h ht
    · have h1 := eq_mul_of_add_of_nonneg hcont h (neg_nonneg.2 ht)
      rw [Pi.single_neg, hOodd] at h1
      linarith
  have hOlin : ∀ v, O v = ∑ i, v i * O (Pi.single i 1) := by
    have h0 : O 0 = 0 := by
      have h := hOadd 0 0 (by simp)
      rw [add_zero] at h
      linarith
    have h : ∀ (v : Fin d → ℝ) (s : Finset (Fin d)),
        O (∑ i ∈ s, Pi.single i (v i)) = ∑ i ∈ s, O (Pi.single i (v i)) := by
      intro v s
      induction s using Finset.induction with
      | empty => simpa using h0
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hOadd, ih]
        rw [dotProduct_sum]
        exact Finset.sum_eq_zero fun j hj =>
          horth a j _ _ (fun h => ha (h ▸ hj))
    intro v
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [h v]
    exact Finset.sum_congr rfl fun i _ => haxis i (v i)
  -- the even part depends only on the length
  have hlen : ∀ a b : Fin d → ℝ, a ⬝ᵥ a = b ⬝ᵥ b → E a = E b := by
    intro a b h
    obtain ⟨p, hp⟩ : ∃ p : Fin d → ℝ, p = (1 / 2 : ℝ) • (a + b) := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q : Fin d → ℝ, q = (1 / 2 : ℝ) • (a - b) := ⟨_, rfl⟩
    have hpq : p ⬝ᵥ q = 0 := by
      simp only [hp, hq, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_sub,
        smul_eq_mul, dotProduct_comm b a, h]
      ring
    have ha : a = p + q := by rw [hp, hq]; module
    have hb : b = p + -q := by rw [hp, hq]; module
    rw [ha, hb, hEadd p q hpq, hEadd p (-q) (by rw [dotProduct_neg, hpq, neg_zero]), hEeven]
  obtain ⟨i, j, hij⟩ := exists_pair_ne (Fin d)
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, h = fun s => E (Pi.single i (√s)) := ⟨_, rfl⟩
  have hsingle : ∀ (k : Fin d) (s : ℝ), 0 ≤ s →
      (Pi.single k (√s) : Fin d → ℝ) ⬝ᵥ Pi.single k (√s) = s := fun k s hs => by
    rw [single_dotProduct, Pi.single_eq_same, Real.mul_self_sqrt hs]
  have hE_h : ∀ v, E v = h (radiusSq v) := by
    intro v
    rw [hh]
    exact hlen _ _ (by rw [hsingle i _ (radiusSq_nonneg v), radiusSq_eq_self_dotProduct])
  have hhc : Continuous h := by
    rw [hh]
    exact hEc.comp ((continuous_pi_single i).comp Real.continuous_sqrt)
  have hhadd : ∀ s t, 0 ≤ s → 0 ≤ t → h (s + t) = h s + h t := by
    intro s t hs ht
    have h1 : E (Pi.single i (√(s + t))) = E (Pi.single i (√s) + Pi.single j (√t)) := by
      refine hlen _ _ ?_
      rw [hsingle i _ (add_nonneg hs ht), add_dotProduct, dotProduct_add, dotProduct_add,
        hsingle i s hs, hsingle j t ht, horth i j _ _ hij, horth j i _ _ hij.symm]
      ring
    have h2 : E (Pi.single j (√t)) = E (Pi.single i (√t)) :=
      hlen _ _ (by rw [hsingle j t ht, hsingle i t ht])
    simp only [hh]
    rw [h1, hEadd _ _ (horth i j _ _ hij), h2]
  refine ⟨fun i => O (Pi.single i 1), h 1, fun v => ?_⟩
  rw [hψOE, hOlin v, hE_h, eq_mul_of_add_of_nonneg hhc hhadd (radiusSq_nonneg v), dotProduct,
    mul_comm (radiusSq v)]
  simp only [mul_comm]

end PhysicsMath.Mathematics
