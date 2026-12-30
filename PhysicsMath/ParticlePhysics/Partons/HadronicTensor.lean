module

public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import PhysicsMath.Mathematics.MinkowskiReflection
public import PhysicsMath.SpaceTime.Minkowski.Inequalities

/-!
# The two structure functions of the proton

An electron `k → k'` scatters on a target of momentum `p` by the exchange of one photon of momentum
`q = k - k'`. Everything that the electron can learn about the target is a tensor `W^{μν}`,
contracted with the tensor `L_{μν}` of the electron. For unpolarized scattering `W` is real and
symmetric, depends on `p` and `q` only, and the current is conserved, `q_μ W^{μν} = 0`. Then

`W^{μν} = W₁ (-η^{μν} + q^μ q^ν/q²) + W₂ p̂^μ p̂^ν`, `p̂ = p - (p·q/q²) q`,

so the target enters through two numbers only, whatever it consists of.

Here `W` is the bilinear form `W(a, b) = W^{μν} a_μ b_ν` of two four-vectors `a`, `b`, with
`a_μ = η_{μν} a^ν`. With `F₁ = W₁`, `F₂ = (p·q) W₂`, `x = Q²/(2p·q)`, `y = (p·q)/(p·k)` and
`Q² = -q²` the contraction with `L_{μν} = 2(k_μ k'_ν + k'_μ k_ν - η_{μν} k·k')` for an electron
without mass is exactly

`L_{μν} W^{μν} = (4 p·k/y) (x y² F₁ + (1 - y) F₂) - p² Q² W₂`.

## Physical assumptions
The exchange of one photon between the electron and the target (input). That the sum over the final
states of the target gives a real symmetric tensor that is covariant and conserved.

## Main definitions
- `IsHadronicTensor p q W`: symmetric, conserved, invariant under the Lorentz transformations that
  fix `p` and `q`
- `transverseMomentum p q` (`p̂`), `structureForm p q W₁ W₂`
- `electronTensor k k'` (`L`), `tensorContraction`

## Main results
- `IsHadronicTensor.existsUnique_structureForm`: **two structure functions**
- `isHadronicTensor_structureForm`: the converse
- `nonneg_of_structureForm_nonneg`: positivity of `W`
- `tensorContraction_electron`: the contraction with the tensor of the electron

## Not covered
Polarized scattering, the exchange of two photons or of a `Z` boson, the calculation of `W` from
the states of the target.

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*
- J. D. Bjorken, *Asymptotic Sum Rules at Infinite Momentum*, Phys. Rev. 179, 1547 (1969)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.Partons

open PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski

variable {p q k k' : FourVector} {W : LinearMap.BilinForm ℝ FourVector}

/-- **The tensor of a target**, as the bilinear form `W(a, b) = W^{μν} a_μ b_ν`: symmetric,
`q_μ W^{μν} = 0`, and built from `p` and `q` only, that is, invariant under every Lorentz
transformation (also the reflections) that fixes `p` and `q`. -/
structure IsHadronicTensor (p q : FourVector) (W : LinearMap.BilinForm ℝ FourVector) : Prop where
  /-- `W^{μν} = W^{νμ}`. -/
  symm : ∀ a b, W a b = W b a
  /-- The current is conserved: `q_μ W^{μν} = 0`. -/
  conserved : ∀ b, W q b = 0
  /-- `W` depends on `p` and `q` only. -/
  invariant : ∀ Λ : lorentzGroup, Λ.1 p = p → Λ.1 q = q → ∀ a b, W (Λ.1 a) (Λ.1 b) = W a b

/-- `p̂ = p - (p·q/q²) q`, the part of `p` orthogonal to `q`. -/
noncomputable def transverseMomentum (p q : FourVector) : FourVector :=
  p - (minkowski p q / minkowski q q) • q

/-- `W₁ (-η^{μν} + q^μ q^ν/q²) + W₂ p̂^μ p̂^ν` as a bilinear form. -/
noncomputable def structureForm (p q : FourVector) (W₁ W₂ : ℝ) :
    LinearMap.BilinForm ℝ FourVector :=
  W₁ • ((minkowski q q)⁻¹ • LinearMap.BilinForm.linMulLin (minkowski q) (minkowski q) - minkowski)
    + W₂ • LinearMap.BilinForm.linMulLin (minkowski (transverseMomentum p q))
      (minkowski (transverseMomentum p q))

theorem structureForm_apply (p q : FourVector) (W₁ W₂ : ℝ) (a b : FourVector) :
    structureForm p q W₁ W₂ a b
      = W₁ * (minkowski q a * minkowski q b / minkowski q q - minkowski a b)
        + W₂ * (minkowski (transverseMomentum p q) a * minkowski (transverseMomentum p q) b) := by
  simp only [structureForm, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.BilinForm.linMulLin_apply, smul_eq_mul]
  ring

theorem minkowski_transverseMomentum_q (hq : minkowski q q ≠ 0) :
    minkowski (transverseMomentum p q) q = 0 := by
  rw [transverseMomentum, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, div_mul_cancel₀ _ hq, sub_self]

/-- `p̂² = p² - (p·q)²/q²`. -/
theorem minkowski_transverseMomentum_self (hq : minkowski q q ≠ 0) :
    minkowski (transverseMomentum p q) (transverseMomentum p q)
      = minkowski p p - minkowski p q ^ 2 / minkowski q q := by
  conv_lhs => arg 2; rw [transverseMomentum]
  rw [map_sub, map_smul, minkowski_transverseMomentum_q hq, smul_zero, sub_zero,
    transverseMomentum, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, minkowski_comm q p]
  ring

/-- `p̂² ≠ 0` if `p` is timelike and `q` is not parallel to it. -/
theorem minkowski_transverseMomentum_ne_zero (hp : IsTimelike p) (hq : minkowski q q ≠ 0)
    (hpq : ∀ c : ℝ, q ≠ c • p) :
    minkowski (transverseMomentum p q) (transverseMomentum p q) ≠ 0 := by
  have hne : transverseMomentum p q ≠ 0 := by
    intro h
    rw [transverseMomentum, sub_eq_zero] at h
    have hc : minkowski p q / minkowski q q ≠ 0 := by
      intro hc
      rw [hc, zero_smul] at h
      rw [IsTimelike, h, map_zero] at hp
      exact lt_irrefl _ hp
    exact hpq (minkowski p q / minkowski q q)⁻¹ ((eq_inv_smul_iff₀ hc).2 h.symm)
  intro h0
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · have h1 := minkowski_transverseMomentum_self (p := p) hq
    have h2 : minkowski p q ^ 2 / minkowski q q ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg.le
    unfold IsTimelike at hp
    linarith
  · exact hne (eq_zero_of_orthogonal_timelike (u := q) hpos
      ((minkowski_comm _ _).trans (minkowski_transverseMomentum_q hq)) h0.symm.le)

/-- A nonzero vector orthogonal to a timelike one is spacelike. -/
private theorem neg_of_orthogonal (hp : IsTimelike p) {n : FourVector} (hn : n ≠ 0)
    (hnp : minkowski n p = 0) : minkowski n n < 0 := by
  by_contra h
  exact hn (eq_zero_of_orthogonal_timelike hp ((minkowski_comm _ _).trans hnp) (not_lt.1 h))

/-- The converse of the decomposition: every such form is a tensor of a target. -/
theorem isHadronicTensor_structureForm (hq : minkowski q q ≠ 0) (W₁ W₂ : ℝ) :
    IsHadronicTensor p q (structureForm p q W₁ W₂) where
  symm a b := by
    rw [structureForm_apply, structureForm_apply, minkowski_comm a b]
    ring
  conserved b := by
    rw [structureForm_apply, minkowski_transverseMomentum_q hq, mul_div_cancel_left₀ _ hq]
    ring
  invariant Λ hΛp hΛq a b := by
    have hh : Λ.1 (transverseMomentum p q) = transverseMomentum p q := by
      rw [transverseMomentum, map_sub, map_smul, hΛp, hΛq]
    have h1 : ∀ v, minkowski q (Λ.1 v) = minkowski q v := fun v => by
      conv_lhs => rw [← hΛq]
      exact Λ.2 q v
    have h2 : ∀ v, minkowski (transverseMomentum p q) (Λ.1 v)
        = minkowski (transverseMomentum p q) v := fun v => by
      conv_lhs => rw [← hh]
      exact Λ.2 _ v
    rw [structureForm_apply, structureForm_apply, h1, h1, h2, h2, Λ.2 a b]

/-- The numbers `W₁`, `W₂` of a form of this shape are determined by it. -/
theorem structureForm_injective (hp : IsTimelike p) (hq : minkowski q q ≠ 0)
    (hpq : ∀ c : ℝ, q ≠ c • p) {a₁ a₂ b₁ b₂ : ℝ}
    (h : structureForm p q a₁ a₂ = structureForm p q b₁ b₂) : a₁ = b₁ ∧ a₂ = b₂ := by
  obtain ⟨n, hn0, hnp, hnq⟩ := exists_ne_zero_orthogonal p q
  have hnn := neg_of_orthogonal hp hn0 hnp
  have hph := minkowski_transverseMomentum_ne_zero hp hq hpq
  have hqn : minkowski q n = 0 := (minkowski_comm _ _).trans hnq
  have hhn : minkowski (transverseMomentum p q) n = 0 := by
    rw [transverseMomentum, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      minkowski_comm p n, hnp, hqn, smul_zero, sub_zero]
  have e1 := congrArg (fun B : LinearMap.BilinForm ℝ FourVector => B n n) h
  simp only [structureForm_apply, hqn, hhn, mul_zero, zero_div, zero_sub, add_zero,
    mul_neg, neg_inj] at e1
  have h1 : a₁ = b₁ := mul_right_cancel₀ hnn.ne e1
  refine ⟨h1, ?_⟩
  have e2 := congrArg (fun B : LinearMap.BilinForm ℝ FourVector =>
    B (transverseMomentum p q) (transverseMomentum p q)) h
  have hqh : minkowski q (transverseMomentum p q) = 0 :=
    (minkowski_comm _ _).trans (minkowski_transverseMomentum_q hq)
  simp only [structureForm_apply, hqh, mul_zero, zero_div, zero_sub, h1,
    add_right_inj] at e2
  exact mul_right_cancel₀ (mul_ne_zero hph hph) e2

/-- On the vectors orthogonal to `p` and `q` the tensor is a multiple of the metric, and it has
no components between them and `p`. -/
private theorem IsHadronicTensor.exists_on_orthogonal (h : IsHadronicTensor p q W)
    (hp : IsTimelike p) :
    ∃ c : ℝ, (∀ n, minkowski n p = 0 → minkowski n q = 0 → W p n = 0) ∧
      ∀ n m, minkowski n p = 0 → minkowski n q = 0 → minkowski m p = 0 → minkowski m q = 0 →
        W n m = c * minkowski n m := by
  set V : FourVector → Prop := fun n => minkowski n p = 0 ∧ minkowski n q = 0 with hV
  have hrefl : ∀ n, V n → ∀ hn : minkowski n n ≠ 0, ∀ a b : FourVector,
      W ((minkowskiReflection n hn).1 a) ((minkowskiReflection n hn).1 b) = W a b :=
    fun n hn h0 => h.invariant _ (minkowskiReflection_of_orthogonal h0 hn.1)
      (minkowskiReflection_of_orthogonal h0 hn.2)
  have hneg : ∀ n, V n → n ≠ 0 → minkowski n n < 0 := fun n hn h0 =>
    neg_of_orthogonal hp h0 hn.1
  have hpn : ∀ n, V n → W p n = 0 := by
    intro n hn
    rcases eq_or_ne n 0 with h0 | h0
    · rw [h0, map_zero]
    have hnn := (hneg n hn h0).ne
    have e := hrefl n hn hnn p n
    rw [minkowskiReflection_of_orthogonal hnn hn.1, minkowskiReflection_self, map_neg] at e
    linarith
  obtain ⟨n₀, hn₀, hn₀p, hn₀q⟩ := exists_ne_zero_orthogonal p q
  have hV₀ : V n₀ := ⟨hn₀p, hn₀q⟩
  set c : ℝ := W n₀ n₀ / minkowski n₀ n₀ with hc
  have hdiag : ∀ n, V n → W n n = c * minkowski n n := by
    intro n hn
    rcases eq_or_ne n 0 with h0 | h0
    · simp [h0]
    have h1 := hneg n hn h0
    have h2 := hneg n₀ hV₀ hn₀
    set s : ℝ := √(minkowski n n / minkowski n₀ n₀) with hs
    have hs2 : s ^ 2 = minkowski n n / minkowski n₀ n₀ :=
      Real.sq_sqrt (div_pos_of_neg_of_neg h1 h2).le
    have hsq : minkowski (s • n₀) (s • n₀) = minkowski n n := by
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
        hs2, div_mul_cancel₀ _ h2.ne]
    have hWm : W (s • n₀) (s • n₀) = c * minkowski n n := by
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
        hs2, hc]
      ring
    rcases eq_or_ne (n - s • n₀) 0 with h3 | h3
    · exact (congrArg (fun v => W v v) (sub_eq_zero.1 h3)).trans hWm
    have hVd : V (n - s • n₀) := by
      constructor
      · rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hn.1, hn₀p,
          smul_zero, sub_zero]
      · rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hn.2, hn₀q,
          smul_zero, sub_zero]
    have hd := (hneg _ hVd h3).ne
    have e := hrefl _ hVd hd n n
    rw [minkowskiReflection_swap hsq.symm hd] at e
    rw [← e, hWm]
  have hVW : ∀ n m, V n → V m → W n m = c * minkowski n m := by
    intro n m hn hm
    have hnm : V (n + m) := by
      constructor
      · rw [map_add, LinearMap.add_apply, hn.1, hm.1, add_zero]
      · rw [map_add, LinearMap.add_apply, hn.2, hm.2, add_zero]
    have e := hdiag _ hnm
    simp only [map_add, LinearMap.add_apply, hdiag n hn, hdiag m hm, h.symm m n,
      minkowski_comm m n] at e
    linear_combination e / 2
  exact ⟨c, fun n h1 h2 => hpn n ⟨h1, h2⟩,
    fun n m h1 h2 h3 h4 => hVW n m ⟨h1, h2⟩ ⟨h3, h4⟩⟩

/-- **Two structure functions**: the tensor of a target of momentum `p` (`p² > 0`), for a momentum
transfer `q` with `q² ≠ 0` that is not parallel to `p`, is
`W₁ (-η + q q/q²) + W₂ p̂ p̂` with unique numbers `W₁`, `W₂`. -/
theorem IsHadronicTensor.existsUnique_structureForm (h : IsHadronicTensor p q W)
    (hp : IsTimelike p) (hq : minkowski q q ≠ 0) (hpq : ∀ c : ℝ, q ≠ c • p) :
    ∃! w : ℝ × ℝ, W = structureForm p q w.1 w.2 := by
  set ph := transverseMomentum p q with hph
  have hph0 : minkowski ph ph ≠ 0 := minkowski_transverseMomentum_ne_zero hp hq hpq
  have hphq : minkowski ph q = 0 := minkowski_transverseMomentum_q hq
  have hqph : minkowski q ph = 0 := (minkowski_comm _ _).trans hphq
  have hpe : p = ph + (minkowski p q / minkowski q q) • q := by
    rw [hph, transverseMomentum, sub_add_cancel]
  -- on the vectors orthogonal to `p` and `q` the tensor is a multiple of the metric
  set V : FourVector → Prop := fun n => minkowski n p = 0 ∧ minkowski n q = 0 with hV
  obtain ⟨c, hpn', hVW'⟩ := h.exists_on_orthogonal hp
  have hpn : ∀ n, V n → W p n = 0 := fun n hn => hpn' n hn.1 hn.2
  have hVW : ∀ n m, V n → V m → W n m = c * minkowski n m := fun n m hn hm =>
    hVW' n m hn.1 hn.2 hm.1 hm.2
  -- decomposition of an arbitrary vector
  set α : FourVector → ℝ := fun a => minkowski ph a / minkowski ph ph with hα
  set β : FourVector → ℝ := fun a => minkowski q a / minkowski q q with hβ
  set perp : FourVector → FourVector := fun a => a - α a • ph - β a • q with hperp
  have hdec : ∀ a, a = α a • ph + β a • q + perp a := fun a => by
    simp only [hperp]
    abel
  have hperp_ph : ∀ a, minkowski (perp a) ph = 0 := fun a => by
    simp only [hperp, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hqph, mul_zero, hα, div_mul_cancel₀ _ hph0, minkowski_comm a ph, sub_self]
  have hperp_q : ∀ a, minkowski (perp a) q = 0 := fun a => by
    simp only [hperp, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hphq, mul_zero, sub_zero, hβ, div_mul_cancel₀ _ hq, minkowski_comm a q, sub_self]
  have hperpV : ∀ a, V (perp a) := fun a => by
    refine ⟨?_, hperp_q a⟩
    conv_lhs => arg 2; rw [hpe]
    rw [map_add, map_smul, hperp_ph, hperp_q, smul_zero, add_zero]
  have hqW : ∀ b, W b q = 0 := fun b => by rw [h.symm, h.conserved]
  have hphn : ∀ n, V n → W ph n = 0 := fun n hn => by
    rw [hph, transverseMomentum, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      hpn n hn, h.conserved, smul_zero, sub_zero]
  have hex : W = structureForm p q (-c)
      ((W ph ph - c * minkowski ph ph) / minkowski ph ph ^ 2) := by
    refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
    have hWab : W a b = α a * α b * W ph ph + c * minkowski (perp a) (perp b) := by
      conv_lhs => rw [hdec a, hdec b]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        h.conserved, hqW, mul_zero, add_zero, zero_add, hphn _ (hperpV b),
        h.symm (perp a) ph, hphn _ (hperpV a), hVW _ _ (hperpV a) (hperpV b)]
      ring
    have hmab : minkowski (perp a) (perp b)
        = minkowski a b - α a * α b * minkowski ph ph - β a * β b * minkowski q q := by
      have e : minkowski a b = minkowski (α a • ph + β a • q + perp a)
          (α b • ph + β b • q + perp b) := by rw [← hdec a, ← hdec b]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hperp_ph, hperp_q, minkowski_comm ph (perp b), minkowski_comm q (perp b), hphq, hqph,
        mul_zero, add_zero, zero_add] at e
      linear_combination -e
    rw [structureForm_apply, ← hph, hWab, hmab]
    simp only [hα, hβ]
    field_simp
    ring
  refine ⟨(-c, (W ph ph - c * minkowski ph ph) / minkowski ph ph ^ 2), hex, fun w hw => ?_⟩
  obtain ⟨h1, h2⟩ := structureForm_injective hp hq hpq (hw.symm.trans hex)
  exact Prod.ext h1 h2

/-- **Positivity**: if `W^{μν} a_μ a_ν ≥ 0` and `q² < 0`, then `W₁ ≥ 0` (transverse photon) and
`(p² - (p·q)²/q²) W₂ - W₁ ≥ 0` (longitudinal photon). -/
theorem nonneg_of_structureForm_nonneg {W₁ W₂ : ℝ} (hp : IsTimelike p)
    (hq : minkowski q q < 0) (hW : ∀ a, 0 ≤ structureForm p q W₁ W₂ a a) :
    0 ≤ W₁ ∧ 0 ≤ (minkowski p p - minkowski p q ^ 2 / minkowski q q) * W₂ - W₁ := by
  have hq0 := hq.ne
  have hqh : minkowski q (transverseMomentum p q) = 0 :=
    (minkowski_comm _ _).trans (minkowski_transverseMomentum_q hq0)
  constructor
  · obtain ⟨n, hn0, hnp, hnq⟩ := exists_ne_zero_orthogonal p q
    have hnn := neg_of_orthogonal hp hn0 hnp
    have hqn : minkowski q n = 0 := (minkowski_comm _ _).trans hnq
    have hhn : minkowski (transverseMomentum p q) n = 0 := by
      rw [transverseMomentum, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        minkowski_comm p n, hnp, hqn, smul_zero, sub_zero]
    have h := hW n
    rw [structureForm_apply, hqn, hhn] at h
    simp only [mul_zero, zero_div, zero_sub, add_zero, mul_neg, Left.nonneg_neg_iff] at h
    exact nonneg_of_mul_nonpos_left h hnn
  · have hph : 0 < minkowski (transverseMomentum p q) (transverseMomentum p q) := by
      rw [minkowski_transverseMomentum_self hq0]
      have : minkowski p q ^ 2 / minkowski q q ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hq.le
      unfold IsTimelike at hp
      linarith
    have h := hW (transverseMomentum p q)
    rw [structureForm_apply, hqh, ← minkowski_transverseMomentum_self hq0] at *
    refine nonneg_of_mul_nonneg_left (b := minkowski (transverseMomentum p q)
      (transverseMomentum p q)) (h.trans_eq ?_) hph
    ring

/-! ### The contraction with the tensor of the electron -/

/-- The tensor of the electron `L_{μν} = 2(k_μ k'_ν + k'_μ k_ν - η_{μν} k·k')`, as the form
`L(a, b) = L_{μν} a^μ b^ν`. -/
noncomputable def electronTensor (k k' : FourVector) : LinearMap.BilinForm ℝ FourVector :=
  (2 : ℝ) • (LinearMap.BilinForm.linMulLin (minkowski k) (minkowski k')
    + LinearMap.BilinForm.linMulLin (minkowski k') (minkowski k)
    - minkowski k k' • minkowski)

theorem electronTensor_apply (k k' a b : FourVector) :
    electronTensor k k' a b = 2 * (minkowski k a * minkowski k' b
      + minkowski k' a * minkowski k b - minkowski k k' * minkowski a b) := by
  simp only [electronTensor, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.BilinForm.linMulLin_apply, smul_eq_mul]

/-- The contraction `L_{μν} W^{μν}` of two tensors given as bilinear forms. -/
noncomputable def tensorContraction (L W : LinearMap.BilinForm ℝ FourVector) : ℝ :=
  ∑ μ, ∑ ν, metricSign μ * metricSign ν * L (Pi.single μ 1) (Pi.single ν 1)
    * W (Pi.single μ 1) (Pi.single ν 1)

private theorem sum_metricSign_smul (a : FourVector) :
    ∑ μ, (metricSign μ * minkowski a (Pi.single μ 1)) • (Pi.single μ 1 : FourVector) = a := by
  conv_rhs => rw [pi_eq_sum_univ' a]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [minkowski_single_right, ← mul_assoc, metricSign_mul_self, one_mul]

/-- The contraction with a product `a^μ b^ν` is `L(a, b)`. -/
theorem tensorContraction_linMulLin (L : LinearMap.BilinForm ℝ FourVector) (a b : FourVector) :
    tensorContraction L (LinearMap.BilinForm.linMulLin (minkowski a) (minkowski b)) = L a b := by
  conv_rhs => rw [← sum_metricSign_smul a, ← sum_metricSign_smul b]
  simp only [tensorContraction, LinearMap.BilinForm.linMulLin_apply, map_sum,
    LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

/-- The contraction with the metric is the trace. -/
theorem tensorContraction_minkowski (L : LinearMap.BilinForm ℝ FourVector) :
    tensorContraction L minkowski = ∑ μ, metricSign μ * L (Pi.single μ 1) (Pi.single μ 1) := by
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_eq_single μ (fun ν _ hν => by
    rw [minkowski_single_right, Pi.single_eq_of_ne hν, mul_zero, mul_zero]) (by simp),
    minkowski_single_right, Pi.single_eq_same, mul_one]
  linear_combination (metricSign μ * L (Pi.single μ 1) (Pi.single μ 1)) * metricSign_mul_self μ

private theorem tensorContraction_structureForm (L : LinearMap.BilinForm ℝ FourVector)
    (p q : FourVector) (W₁ W₂ : ℝ) :
    tensorContraction L (structureForm p q W₁ W₂)
      = W₁ * ((minkowski q q)⁻¹ * L q q - tensorContraction L minkowski)
        + W₂ * L (transverseMomentum p q) (transverseMomentum p q) := by
  rw [← tensorContraction_linMulLin L q q, ← tensorContraction_linMulLin L
    (transverseMomentum p q) (transverseMomentum p q)]
  simp only [tensorContraction, structureForm, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, smul_eq_mul, mul_add, mul_sub, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

/-- **The contraction with the tensor of an electron without mass**, `q = k - k'`: with
`Q² = -q²`, `y = (p·q)/(p·k)`, `F₁ = W₁`, `F₂ = (p·q) W₂`,
`L_{μν} W^{μν} = (4 p·k/y) (x y² F₁ + (1 - y) F₂) - p² Q² W₂`, where `x = Q²/(2 p·q)`. -/
theorem tensorContraction_electron (hk : minkowski k k = 0) (hk' : minkowski k' k' = 0)
    (hq : minkowski (k - k') (k - k') ≠ 0) (hpq : minkowski p (k - k') ≠ 0)
    (hpk : minkowski p k ≠ 0) (W₁ W₂ : ℝ) :
    let Q2 := -minkowski (k - k') (k - k')
    let x := Q2 / (2 * minkowski p (k - k'))
    let y := minkowski p (k - k') / minkowski p k
    tensorContraction (electronTensor k k') (structureForm p (k - k') W₁ W₂)
      = 4 * minkowski p k / y * (x * y ^ 2 * W₁ + (1 - y) * (minkowski p (k - k') * W₂))
        - minkowski p p * Q2 * W₂ := by
  intro Q2 x y
  have hqq : minkowski (k - k') (k - k') = -2 * minkowski k k' := by
    simp only [map_sub, LinearMap.sub_apply, minkowski_comm k' k, hk, hk']
    ring
  have hkk : minkowski k k' ≠ 0 := fun h => hq (by rw [hqq, h, mul_zero])
  have htr : tensorContraction (electronTensor k k') minkowski = -4 * minkowski k k' := by
    rw [tensorContraction_minkowski]
    simp only [Fin.sum_univ_four, electronTensor_apply, minkowski_single_right]
    rw [minkowski_apply k k']
    simp [metricSign]
    ring
  have hkq : minkowski k (k - k') = -minkowski k k' := by rw [map_sub, hk, zero_sub]
  have hk'q : minkowski k' (k - k') = minkowski k k' := by
    rw [map_sub, hk', sub_zero, minkowski_comm]
  have hqL : electronTensor k k' (k - k') (k - k') = 0 := by
    rw [electronTensor_apply, hkq, hk'q, hqq]
    ring
  have hpk' : minkowski k' p = minkowski p k - minkowski p (k - k') := by
    rw [map_sub, minkowski_comm k' p]
    ring
  have hkph : minkowski k (transverseMomentum p (k - k'))
      = minkowski p k - minkowski p (k - k') / 2 := by
    rw [transverseMomentum, map_sub, map_smul, smul_eq_mul, hkq, hqq, minkowski_comm k p]
    field_simp
  have hk'ph : minkowski k' (transverseMomentum p (k - k'))
      = minkowski p k - minkowski p (k - k') / 2 := by
    rw [transverseMomentum, map_sub, map_smul, smul_eq_mul, hk'q, hqq, hpk']
    field_simp
    ring
  rw [tensorContraction_structureForm, htr, hqL, electronTensor_apply, hkph, hk'ph,
    minkowski_transverseMomentum_self hq]
  simp only [x, y, Q2, hqq]
  field_simp
  ring

end PhysicsMath.ParticlePhysics.Partons
