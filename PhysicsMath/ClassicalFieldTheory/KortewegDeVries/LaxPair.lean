module

public import Mathlib.Topology.Order.MonotoneConvergence
public import PhysicsMath.ClassicalFieldTheory.KortewegDeVries.ConservationLaws

/-!
# The Lax pair of the equation of Korteweg and de Vries

With the Schrödinger operator `L = -∂² - u` and `B = -4∂³ - 6u∂ - 3u_x`, the operator
`L_t - [B, L]` is multiplication by `-(u_t + 6 u u_x + u_xxx)` (Lax). So for a solution the
operators `L (t)` are all alike, and **the energy of a bound state of the potential `-u (·, t)`
does not depend on the time** (Gardner, Greene, Kruskal and Miura). This is the start of the
inverse scattering method. All statements are exact statements about smooth solutions.

## Main definitions
- `kdvLaxL u`, `kdvLaxB u`

## Main results
- `kdv_lax_identity`, `isKdVSolution_iff_lax`
- `kdv_eigenvalue_const`: bound states keep their energy
- `kdv_eigenvalue_soliton`: the bound state of the solitary wave

## Not covered
The construction of the operators on a Hilbert space and their spectra, the evolution of the
scattering data, and the reconstruction of `u` from them.

## References
- C. S. Gardner, J. M. Greene, M. D. Kruskal, R. M. Miura, *Method for Solving the Korteweg-deVries
  Equation*, Phys. Rev. Lett. **19**, 1095 (1967)
- P. D. Lax, *Integrals of nonlinear equations of evolution and solitary waves*, Commun. Pure Appl.
  Math. **21**, 467 (1968)
-/

@[expose] public section

open Real Filter PhysicsMath.Mathematics
open scoped ContDiff Topology

namespace PhysicsMath.ClassicalFieldTheory.KortewegDeVries

/-- The **Schrödinger operator** `L ψ = -ψ_xx - u ψ`. -/
noncomputable def kdvLaxL (u ψ : smoothPlane) : smoothPlane := -dX (dX ψ) - u * ψ

/-- The second operator of the Lax pair, `B ψ = -4 ψ_xxx - 6 u ψ_x - 3 u_x ψ`. -/
noncomputable def kdvLaxB (u ψ : smoothPlane) : smoothPlane :=
  -(4 * dX (dX (dX ψ))) - 6 * u * dX ψ - 3 * dX u * ψ

private theorem derivation_lit (D : Derivation ℝ smoothPlane smoothPlane) (n : ℕ)
    [n.AtLeastTwo] : D (ofNat(n) : smoothPlane) = 0 :=
  D.map_natCast n

/-- **The Lax identity**: `L_t ψ - [B, L] ψ = -(u_t + 6 u u_x + u_xxx) ψ`, where
`L_t ψ = ∂_t (L ψ) - L (∂_t ψ)`. -/
theorem kdv_lax_identity (u ψ : smoothPlane) :
    dT (kdvLaxL u ψ) - kdvLaxL u (dT ψ)
        - (kdvLaxB u (kdvLaxL u ψ) - kdvLaxL u (kdvLaxB u ψ))
      = -(dT u + 6 * u * dX u + dX (dX (dX u))) * ψ := by
  simp only [kdvLaxL, kdvLaxB, map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul,
    derivation_lit, mul_zero, add_zero, dX_dT_comm]
  ring

/-- `u` solves the equation iff `L_t = [B, L]`. -/
theorem isKdVSolution_iff_lax (u : smoothPlane) :
    IsKdVSolution u ↔ ∀ ψ : smoothPlane, dT (kdvLaxL u ψ) - kdvLaxL u (dT ψ)
      = kdvLaxB u (kdvLaxL u ψ) - kdvLaxL u (kdvLaxB u ψ) := by
  rw [isKdVSolution_iff_smooth]
  constructor
  · intro h ψ
    rw [← sub_eq_zero, kdv_lax_identity, h, neg_zero, zero_mul]
  · intro h
    have := kdv_lax_identity u 1
    rw [sub_eq_zero.2 (h 1), mul_one] at this
    exact neg_eq_zero.1 this.symm

/-- A function on the line that increases or decreases and vanishes far away on both sides is
zero. -/
private theorem eq_zero_of_deriv_eq_const_mul_sq {W f : ℝ → ℝ} {c : ℝ}
    (hW : ∀ x, HasDerivAt W (c * f x ^ 2) x) (h0 : Tendsto W (cocompact ℝ) (𝓝 0)) (x : ℝ) :
    W x = 0 := by
  have hb : Tendsto W atBot (𝓝 0) := h0.mono_left atBot_le_cocompact
  have ht : Tendsto W atTop (𝓝 0) := h0.mono_left atTop_le_cocompact
  have d : Differentiable ℝ W := fun x => (hW x).differentiableAt
  rcases le_total 0 c with hc | hc
  · have m : Monotone W := monotone_of_deriv_nonneg d fun x => by
      rw [(hW x).deriv]
      exact mul_nonneg hc (sq_nonneg _)
    exact le_antisymm (m.ge_of_tendsto ht x) (m.le_of_tendsto hb x)
  · have m : Antitone W := antitone_of_deriv_nonpos d fun x => by
      rw [(hW x).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg _)
    exact le_antisymm (m.ge_of_tendsto hb x) (m.le_of_tendsto ht x)

/-- **Bound states keep their energy**: let `u` be a smooth solution with `u`, `u_x`, `u_xx`
bounded at each time, and `ψ (·, t)` a smooth family of eigenfunctions of `L (t)`,
`L ψ = λ (t) ψ`, none of them zero, such that `ψ`, `ψ_x`, `ψ_t`, `ψ_tx` vanish far away. Then the
eigenvalue `λ` is constant. -/
theorem kdv_eigenvalue_const (u ψ : smoothPlane) (hu : IsKdVSolution u) (lam : ℝ → ℝ)
    (eig : ∀ x t, (kdvLaxL u ψ).1 (x, t) = lam t * ψ.1 (x, t))
    (bounded : ∀ t, ∃ M, ∀ x, |u.1 (x, t)| ≤ M ∧ |(dX u).1 (x, t)| ≤ M ∧
      |(dX (dX u)).1 (x, t)| ≤ M)
    (decay : ∀ t, ∀ f ∈ [ψ, dX ψ, dT ψ, dX (dT ψ)],
      Tendsto (fun x => f.1 (x, t)) (cocompact ℝ) (𝓝 0))
    (ne : ∀ t, ∃ x, ψ.1 (x, t) ≠ 0) (s t : ℝ) : lam s = lam t := by
  have slice : ∀ (f : smoothPlane) (x : ℝ), ContDiff ℝ ∞ fun t => f.1 (x, t) := fun f x =>
    (smoothPlane_contDiff f).comp (contDiff_const.prodMk contDiff_id)
  -- the eigenvalue is smooth, being locally a quotient
  have smooth : ContDiff ℝ ∞ lam := by
    refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
    obtain ⟨x, hx⟩ := ne t₀
    have q : ContDiffAt ℝ ∞ (fun t => (kdvLaxL u ψ).1 (x, t) / ψ.1 (x, t)) t₀ :=
      (slice _ x).contDiffAt.div (slice ψ x).contDiffAt hx
    refine q.congr_of_eventuallyEq ?_
    filter_upwards [(slice ψ x).continuous.continuousAt.eventually_ne hx] with t ht
    rw [eig, mul_div_cancel_right₀ _ ht]
  set Λ : smoothPlane := ⟨fun p => lam p.2, mem_smoothPlane.2 (smooth.comp contDiff_snd)⟩ with hΛ
  have eig' : kdvLaxL u ψ = Λ * ψ := Subtype.ext (funext fun p => eig p.1 p.2)
  have XΛ : dX Λ = 0 := by
    refine Subtype.ext (funext fun p => ?_)
    rw [coe_dX]
    change fstDeriv (fun q : ℝ × ℝ => lam q.2) p = 0
    exact fstDeriv_eq_of_hasDerivAt (smoothPlane_differentiable Λ p)
      (hasDerivAt_const p.1 (lam p.2))
  have TΛ : ∀ x t, (dT Λ).1 (x, t) = deriv lam t := by
    intro x t
    rw [coe_dT]
    exact sndDeriv_eq_of_hasDerivAt (smoothPlane_differentiable Λ _)
      (smooth.differentiable (by simp) t).hasDerivAt
  -- `w = ψ_t - B ψ` satisfies `L w - λ w = λ' ψ`
  set w : smoothPlane := dT ψ - kdvLaxB u ψ with hw
  have Lw : -dX (dX w) - u * w = Λ * w + dT Λ * ψ := by
    have lax := (isKdVSolution_iff_lax u).1 hu ψ
    have BΛ : kdvLaxB u (Λ * ψ) = Λ * kdvLaxB u ψ := by
      simp only [kdvLaxB, Derivation.leibniz, smul_eq_mul, XΛ, mul_zero, add_zero]
      ring
    rw [eig', BΛ, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at lax
    have Lsub : -dX (dX w) - u * w = kdvLaxL u (dT ψ) - kdvLaxL u (kdvLaxB u ψ) := by
      simp only [hw, kdvLaxL, map_sub]
      ring
    rw [Lsub, hw]
    linear_combination -lax
  set W : smoothPlane := ψ * dX w - dX ψ * w with hW
  have XW : dX W = -(dT Λ * ψ ^ 2) := by
    have e : -dX (dX ψ) - u * ψ = Λ * ψ := eig'
    have e' : dX W = ψ * dX (dX w) - dX (dX ψ) * w := by
      simp only [hW, map_sub, Derivation.leibniz, smul_eq_mul]
      ring
    rw [e']
    linear_combination (-ψ) * Lw + w * e
  -- so `W` is monotone in `x`, and it vanishes far away
  have d : ∀ t, deriv lam t = 0 := by
    intro t
    obtain ⟨M, hM⟩ := bounded t
    have lim : ∀ f ∈ [ψ, dX ψ, dT ψ, dX (dT ψ)],
        Tendsto (fun x => f.1 (x, t)) (cocompact ℝ) (𝓝 0) := decay t
    have l0 := lim ψ (by simp)
    have l1 := lim (dX ψ) (by simp)
    have l2 := lim (dT ψ) (by simp)
    have l3 := lim (dX (dT ψ)) (by simp)
    -- a bounded function times one that vanishes far away
    have times : ∀ {a f : ℝ → ℝ}, (∀ x, |a x| ≤ M) → Tendsto f (cocompact ℝ) (𝓝 0) →
        Tendsto (fun x => a x * f x) (cocompact ℝ) (𝓝 0) := fun ha hf =>
      isBoundedUnder_le_mul_tendsto_zero
        (isBoundedUnder_of ⟨M, fun x => (Real.norm_eq_abs _).trans_le (ha x)⟩) hf
    have b0 := fun x => (hM x).1
    have b1 := fun x => (hM x).2.1
    have b2 := fun x => (hM x).2.2
    -- the higher derivatives follow from the eigenvalue equation
    have X2 : dX (dX ψ) = -(u * ψ) - Λ * ψ := by
      have e : -dX (dX ψ) - u * ψ = Λ * ψ := eig'
      linear_combination -e
    have l4 : Tendsto (fun x => (dX (dX ψ)).1 (x, t)) (cocompact ℝ) (𝓝 0) := by
      have h := (times b0 l0).neg.sub (l0.const_mul (lam t))
      simp only [neg_zero, mul_zero, sub_zero] at h
      rw [X2]
      exact h
    have X3 : dX (dX (dX ψ)) = -(u * dX ψ) - dX u * ψ - Λ * dX ψ := by
      rw [X2]
      simp only [map_sub, map_neg, Derivation.leibniz, smul_eq_mul, XΛ, mul_zero, add_zero]
      ring
    have l5 : Tendsto (fun x => (dX (dX (dX ψ))).1 (x, t)) (cocompact ℝ) (𝓝 0) := by
      have h := ((times b0 l1).neg.sub (times b1 l0)).sub (l1.const_mul (lam t))
      simp only [neg_zero, mul_zero, sub_zero] at h
      rw [X3]
      exact h
    have X4 : dX (dX (dX (dX ψ)))
        = -(u * dX (dX ψ)) - 2 * (dX u * dX ψ) - dX (dX u) * ψ - Λ * dX (dX ψ) := by
      rw [X3]
      simp only [map_sub, map_neg, Derivation.leibniz, smul_eq_mul, XΛ, mul_zero, add_zero]
      ring
    have l6 : Tendsto (fun x => (dX (dX (dX (dX ψ)))).1 (x, t)) (cocompact ℝ) (𝓝 0) := by
      have h := (((times b0 l4).neg.sub ((times b1 l1).const_mul 2)).sub (times b2 l0)).sub
        (l4.const_mul (lam t))
      simp only [neg_zero, mul_zero, sub_zero] at h
      rw [X4]
      exact h
    have ew : w = dT ψ + 4 * dX (dX (dX ψ)) + 6 * (u * dX ψ) + 3 * (dX u * ψ) := by
      rw [hw, kdvLaxB]
      ring
    have ew' : dX w = dX (dT ψ) + 4 * dX (dX (dX (dX ψ))) + 6 * (u * dX (dX ψ))
        + 9 * (dX u * dX ψ) + 3 * (dX (dX u) * ψ) := by
      rw [ew]
      simp only [map_add, Derivation.leibniz, smul_eq_mul, derivation_lit, mul_zero, add_zero]
      ring
    have lw : Tendsto (fun x => w.1 (x, t)) (cocompact ℝ) (𝓝 0) := by
      have h := ((l2.add (l5.const_mul 4)).add ((times b0 l1).const_mul 6)).add
        ((times b1 l0).const_mul 3)
      simp only [mul_zero, add_zero] at h
      rw [ew]
      exact h
    have lw' : Tendsto (fun x => (dX w).1 (x, t)) (cocompact ℝ) (𝓝 0) := by
      have h := (((l3.add (l6.const_mul 4)).add ((times b0 l4).const_mul 6)).add
        ((times b1 l1).const_mul 9)).add ((times b2 l0).const_mul 3)
      simp only [mul_zero, add_zero] at h
      rw [ew']
      exact h
    have lW : Tendsto (fun x => W.1 (x, t)) (cocompact ℝ) (𝓝 0) := by
      have h := (l0.mul lw').sub (l1.mul lw)
      simp only [mul_zero, sub_zero] at h
      exact h
    have dW : ∀ x, HasDerivAt (fun x => W.1 (x, t)) (-deriv lam t * ψ.1 (x, t) ^ 2) x := by
      intro x
      have h := hasDerivAt_fstDeriv (p := (x, t)) (smoothPlane_differentiable W _)
      rw [← coe_dX, XW] at h
      refine h.congr_deriv ?_
      change -((dT Λ).1 (x, t) * ψ.1 (x, t) ^ 2) = _
      rw [TΛ, neg_mul]
    have W0 := eq_zero_of_deriv_eq_const_mul_sq dW lW
    obtain ⟨x, hx⟩ := ne t
    have h : -deriv lam t * ψ.1 (x, t) ^ 2 = 0 := by
      refine (dW x).unique ?_
      rw [show (fun x => W.1 (x, t)) = fun _ => (0 : ℝ) from funext W0]
      exact hasDerivAt_const _ _
    exact neg_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (pow_ne_zero 2 hx))
  exact is_const_of_deriv_eq_zero (smooth.differentiable (by simp)) d s t

/-- **The bound state of the solitary wave** with `c = 4κ²` is `1 / cosh (κ (x - 4κ² t - x₀))`,
with the eigenvalue `-κ²`. -/
theorem kdv_eigenvalue_soliton {κ x₀ : ℝ} (hκ : 0 ≤ κ) (u ψ : smoothPlane)
    (hu : ∀ p, u.1 p = kdvSoliton (4 * κ ^ 2) x₀ p)
    (hψ : ∀ p, ψ.1 p = (cosh (κ * (p.1 - 4 * κ ^ 2 * p.2 - x₀)))⁻¹) (p : ℝ × ℝ) :
    (kdvLaxL u ψ).1 p = -κ ^ 2 * ψ.1 p := by
  set y := fun x => κ * (x - 4 * κ ^ 2 * p.2 - x₀) with hy
  have dy : ∀ x, HasDerivAt y κ x := fun x => by
    simpa using (((hasDerivAt_id x).sub_const (4 * κ ^ 2 * p.2)).sub_const x₀).const_mul κ
  have d1 : ∀ x, HasDerivAt (fun x => (cosh (y x))⁻¹)
      (-κ * sinh (y x) / cosh (y x) ^ 2) x := fun x =>
    ((dy x).cosh.inv (cosh_pos _).ne').congr_deriv (by ring)
  have d2 : ∀ x, HasDerivAt (fun x => -κ * sinh (y x) / cosh (y x) ^ 2)
      (κ ^ 2 * (cosh (y x))⁻¹ - 2 * κ ^ 2 * (cosh (y x))⁻¹ ^ 3) x := fun x => by
    have c := (cosh_pos (y x)).ne'
    refine (((dy x).sinh.const_mul (-κ)).div ((dy x).cosh.pow 2)
      (pow_ne_zero 2 c)).congr_deriv ?_
    simp only [Pi.pow_apply]
    push_cast
    field_simp
    linear_combination (-2 * κ ^ 2) * cosh_sq_sub_sinh_sq (y x)
  have X1 : ∀ x, (dX ψ).1 (x, p.2) = -κ * sinh (y x) / cosh (y x) ^ 2 := fun x => by
    rw [coe_dX]
    refine fstDeriv_eq_of_hasDerivAt (smoothPlane_differentiable ψ _) ((d1 x).congr_of_eventuallyEq
      (Eventually.of_forall fun x => hψ (x, p.2)))
  have X2 : (dX (dX ψ)).1 p
      = κ ^ 2 * (cosh (y p.1))⁻¹ - 2 * κ ^ 2 * (cosh (y p.1))⁻¹ ^ 3 := by
    rw [coe_dX]
    exact fstDeriv_eq_of_hasDerivAt (smoothPlane_differentiable _ _)
      ((d2 p.1).congr_of_eventuallyEq (Eventually.of_forall X1))
  have hs : √(4 * κ ^ 2) / 2 = κ := by
    rw [show 4 * κ ^ 2 = (2 * κ) ^ 2 by ring, sqrt_sq (by positivity)]
    ring
  change -(dX (dX ψ)).1 p - u.1 p * ψ.1 p = -κ ^ 2 * ψ.1 p
  have vψ : ψ.1 p = (cosh (y p.1))⁻¹ := hψ p
  have vu : u.1 p = 2 * κ ^ 2 * (cosh (y p.1))⁻¹ ^ 2 := by
    rw [hu, kdvSoliton, hs, inv_pow, ← div_eq_mul_inv]
    ring
  rw [X2, vψ, vu]
  ring

end PhysicsMath.ClassicalFieldTheory.KortewegDeVries
