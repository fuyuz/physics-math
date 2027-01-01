module

public import PhysicsMath.ParticlePhysics.Anomalies.Solution

/-!
# The Yukawa couplings to the Higgs doublet

The fermions get their masses from couplings to one scalar doublet `H` of hypercharge `y_H`:

* `u^c ε Q H` for the up quarks, `d^c H† Q` for the down quarks, `e^c H† L` for the electron.

Each coupling is invariant under the gauge algebra exactly if the hypercharges in it add up to
zero. That the couplings are present is an input describing the system, like its Lagrangian. With
them the hypercharges are unique up to the unit.

## Physical assumptions
`IsAnomalyFree`; the couplings are invariant (`IsYukawaCharged`).

## Main results
- `upVariation_eq`, `downVariation_eq`, `leptonVariation_eq`: the variation of each coupling
- `upVariation_eq_zero_iff` and companions: invariance means that the hypercharges add up to zero
- `cubic_and_yukawa_iff`: the gauge anomalies and the couplings fix all hypercharges, `y_H = N y_q`;
  the anomaly with gravity then vanishes by itself
- `isAnomalyFree_yukawa_nu_iff`: with a right-handed neutrino and its coupling one parameter besides
  the unit is left

## References
- S. Weinberg, *A model of leptons*, Phys. Rev. Lett. 19, 1264 (1967)
- C. Q. Geng, R. E. Marshak, *Uniqueness of quark and lepton representations in the standard model
  from the anomalies viewpoint*, Phys. Rev. D 39, 693 (1989)
-/

@[expose] public section

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.GaugeTheory.YangMills
open scoped Kronecker ComplexConjugate

namespace PhysicsMath.ParticlePhysics.Anomalies

variable {N : ℕ} {h : Hypercharges} {ν : ℝ}

/-! ### The couplings and their invariance -/

/-- The coupling `∑_c u^c_c (Q_c1 H_2 - Q_c2 H_1)` of the up quarks. -/
def upCoupling (Q : Fin N × Fin 2 → ℂ) (u : Fin N → ℂ) (H : Fin 2 → ℂ) : ℂ :=
  H 1 * ((fun c => Q (c, 0)) ⬝ᵥ u) - H 0 * ((fun c => Q (c, 1)) ⬝ᵥ u)

/-- The coupling `∑_c d^c_c H† Q_c` of the down quarks. -/
def downCoupling (Q : Fin N × Fin 2 → ℂ) (d : Fin N → ℂ) (H : Fin 2 → ℂ) : ℂ :=
  conj (H 0) * ((fun c => Q (c, 0)) ⬝ᵥ d) + conj (H 1) * ((fun c => Q (c, 1)) ⬝ᵥ d)

/-- The coupling `e^c H† L` of the electron. -/
def leptonCoupling (L : Fin 2 → ℂ) (e : Fin 1 → ℂ) (H : Fin 2 → ℂ) : ℂ :=
  e 0 * (conj (H 0) * L 0 + conj (H 1) * L 1)

private theorem quarkDoublet_mulVec (y : ℝ) (X : GaugeLie N) (Q : Fin N × Fin 2 → ℂ)
    (a : Fin 2) :
    (fun c => (quarkDoubletRep N y X *ᵥ Q) (c, a))
      = colour X *ᵥ (fun c => Q (c, a))
        + (weak X a 0 • (fun c => Q (c, 0)) + weak X a 1 • (fun c => Q (c, 1)))
        + (I * y * abelian X) • (fun c => Q (c, a)) := by
  funext c
  have h1 : ((colour X ⊗ₖ (1 : CMatrix 2)) *ᵥ Q) (c, a)
      = (colour X *ᵥ fun c => Q (c, a)) c := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      mul_ite,
      mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h2 : (((1 : CMatrix N) ⊗ₖ weak X) *ᵥ Q) (c, a)
      = weak X a 0 * Q (c, 0) + weak X a 1 * Q (c, 1) := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      ite_mul,
      one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Fin.sum_univ_two]
  rw [quarkDoubletRep_apply, add_mulVec, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply,
    Pi.add_apply, h1, h2]
  rfl

/-- The contraction of a colour triplet with an antitriplet is invariant. -/
private theorem colour_invariant (A : CMatrix N) (v w : Fin N → ℂ) :
    (A *ᵥ v) ⬝ᵥ w + v ⬝ᵥ (-Aᵀ *ᵥ w) = 0 := by
  rw [neg_mulVec, dotProduct_neg, dotProduct_mulVec v, vecMul_transpose, add_neg_cancel]

private theorem antiquark_mulVec (y : ℝ) (X : GaugeLie N) (u : Fin N → ℂ) :
    antiquarkRep N y X *ᵥ u = -(colour X)ᵀ *ᵥ u + (I * y * abelian X) • u := by
  rw [antiquarkRep_apply, add_mulVec, smul_mulVec, one_mulVec]

private theorem doublet_mulVec (y : ℝ) (X : GaugeLie N) (v : Fin 2 → ℂ) (a : Fin 2) :
    (doubletRep N y X *ᵥ v) a
      = weak X a 0 * v 0 + weak X a 1 * v 1 + (I * y * abelian X) * v a := by
  rw [doubletRep_apply, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_two]

private theorem weak_one_one (X : GaugeLie N) : weak X 1 1 = -weak X 0 0 := by
  have h := trace_weak X
  rw [trace_fin_two] at h
  exact eq_neg_of_add_eq_zero_right h

private theorem conj_weak (X : GaugeLie N) (i j : Fin 2) : conj (weak X i j) = -weak X j i := by
  have h := congrFun (congrFun (mem_specialUnitaryAlgebra.1 X.2.1.2).1 j) i
  exact h

/-- The change of the up coupling under the element `X` of the gauge algebra. -/
noncomputable def upVariation (yq yu yH : ℝ) (X : GaugeLie N) (Q : Fin N × Fin 2 → ℂ)
    (u : Fin N → ℂ) (H : Fin 2 → ℂ) : ℂ :=
  upCoupling (quarkDoubletRep N yq X *ᵥ Q) u H + upCoupling Q (antiquarkRep N yu X *ᵥ u) H
    + upCoupling Q u (doubletRep N yH X *ᵥ H)

/-- The change of the down coupling under `X`. -/
noncomputable def downVariation (yq yd yH : ℝ) (X : GaugeLie N) (Q : Fin N × Fin 2 → ℂ)
    (d : Fin N → ℂ) (H : Fin 2 → ℂ) : ℂ :=
  downCoupling (quarkDoubletRep N yq X *ᵥ Q) d H + downCoupling Q (antiquarkRep N yd X *ᵥ d) H
    + downCoupling Q d (doubletRep N yH X *ᵥ H)

/-- The change of the electron's coupling under `X`. -/
noncomputable def leptonVariation (yl ye yH : ℝ) (X : GaugeLie N) (L : Fin 2 → ℂ)
    (e : Fin 1 → ℂ) (H : Fin 2 → ℂ) : ℂ :=
  leptonCoupling (doubletRep N yl X *ᵥ L) e H
    + leptonCoupling L (phaseRep N (Fin 1) ye X *ᵥ e) H
    + leptonCoupling L e (doubletRep N yH X *ᵥ H)

theorem upVariation_eq (yq yu yH : ℝ) (X : GaugeLie N) (Q : Fin N × Fin 2 → ℂ)
    (u : Fin N → ℂ) (H : Fin 2 → ℂ) :
    upVariation yq yu yH X Q u H = I * abelian X * (yq + yu + yH) * upCoupling Q u H := by
  have h0 := colour_invariant (colour X) (fun c => Q (c, 0)) u
  have h1 := colour_invariant (colour X) (fun c => Q (c, 1)) u
  simp only [upVariation, upCoupling, quarkDoublet_mulVec, antiquark_mulVec, doublet_mulVec,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    weak_one_one]
  linear_combination H 1 * h0 - H 0 * h1

theorem downVariation_eq (yq yd yH : ℝ) (X : GaugeLie N) (Q : Fin N × Fin 2 → ℂ)
    (d : Fin N → ℂ) (H : Fin 2 → ℂ) :
    downVariation yq yd yH X Q d H = I * abelian X * (yq + yd - yH) * downCoupling Q d H := by
  have h0 := colour_invariant (colour X) (fun c => Q (c, 0)) d
  have h1 := colour_invariant (colour X) (fun c => Q (c, 1)) d
  simp only [downVariation, downCoupling, quarkDoublet_mulVec, antiquark_mulVec, doublet_mulVec,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, map_add,
    map_mul, conj_I, conj_ofReal, conj_weak]
  linear_combination conj (H 0) * h0 + conj (H 1) * h1

theorem leptonVariation_eq (yl ye yH : ℝ) (X : GaugeLie N) (L : Fin 2 → ℂ) (e : Fin 1 → ℂ)
    (H : Fin 2 → ℂ) :
    leptonVariation yl ye yH X L e H
      = I * abelian X * (yl + ye - yH) * leptonCoupling L e H := by
  have he : (phaseRep N (Fin 1) ye X *ᵥ e) 0 = I * ye * abelian X * e 0 := by
    rw [phaseRep_apply, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
  simp only [leptonVariation, leptonCoupling, he, doublet_mulVec, map_add, map_mul, conj_I,
    conj_ofReal, conj_weak]
  ring

private theorem abelian_coefficient_eq_zero {y : ℝ} (hy : I * (1 : ℝ) * (y : ℂ) * 1 = 0) :
    y = 0 := by
  rw [ofReal_one, mul_one, mul_one] at hy
  exact ofReal_eq_zero.1 ((mul_eq_zero.1 hy).resolve_left I_ne_zero)

/-- **The up coupling is gauge invariant** exactly if `y_q + y_u + y_H = 0`. -/
theorem upVariation_eq_zero_iff (hN : N ≠ 0) (yq yu yH : ℝ) :
    (∀ X Q u H, upVariation (N := N) yq yu yH X Q u H = 0) ↔ yq + yu + yH = 0 := by
  constructor
  · intro hv
    set c : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
    have h1 := hv (0, 0, 1) (Pi.single (c, 0) 1) (Pi.single c 1) (Pi.single 1 1)
    have hc : upCoupling (Pi.single (c, 0) 1) (Pi.single c 1) (Pi.single 1 1) = 1 := by
      have hf : (fun k : Fin N => (Pi.single (c, 0) 1 : Fin N × Fin 2 → ℂ) (k, 0))
          = Pi.single c 1 := by
        funext k
        simp [Pi.single_apply, Prod.ext_iff]
      rw [upCoupling, hf]
      simp
    have ha : abelian (N := N) (0, 0, 1) = 1 := rfl
    rw [upVariation_eq, hc, ha] at h1
    exact abelian_coefficient_eq_zero (by push_cast at h1 ⊢; exact h1)
  · intro hy X Q u H
    have hy' : (yq : ℂ) + yu + yH = 0 := by exact_mod_cast hy
    rw [upVariation_eq, hy', mul_zero, zero_mul]

/-- The down coupling is gauge invariant exactly if `y_q + y_d - y_H = 0`. -/
theorem downVariation_eq_zero_iff (hN : N ≠ 0) (yq yd yH : ℝ) :
    (∀ X Q d H, downVariation (N := N) yq yd yH X Q d H = 0) ↔ yq + yd - yH = 0 := by
  constructor
  · intro hv
    set c : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
    have h1 := hv (0, 0, 1) (Pi.single (c, 0) 1) (Pi.single c 1) (Pi.single 0 1)
    have hc : downCoupling (Pi.single (c, 0) 1) (Pi.single c 1) (Pi.single 0 1) = 1 := by
      have hf : (fun k : Fin N => (Pi.single (c, 0) 1 : Fin N × Fin 2 → ℂ) (k, 0))
          = Pi.single c 1 := by
        funext k
        simp [Pi.single_apply, Prod.ext_iff]
      rw [downCoupling, hf]
      simp
    have ha : abelian (N := N) (0, 0, 1) = 1 := rfl
    rw [downVariation_eq, hc, ha] at h1
    exact abelian_coefficient_eq_zero (by push_cast at h1 ⊢; exact h1)
  · intro hy X Q d H
    have hy' : (yq : ℂ) + yd - yH = 0 := by exact_mod_cast hy
    rw [downVariation_eq, hy', mul_zero, zero_mul]

/-- The electron's coupling is gauge invariant exactly if `y_l + y_e - y_H = 0`. -/
theorem leptonVariation_eq_zero_iff (yl ye yH : ℝ) :
    (∀ X L e H, leptonVariation (N := N) yl ye yH X L e H = 0) ↔ yl + ye - yH = 0 := by
  constructor
  · intro hv
    have h1 := hv (0, 0, 1) (Pi.single 0 1) (fun _ => 1) (Pi.single 0 1)
    have hc : leptonCoupling (Pi.single 0 1) (fun _ => 1) (Pi.single 0 1) = 1 := by
      simp [leptonCoupling]
    have ha : abelian (N := N) (0, 0, 1) = 1 := rfl
    rw [leptonVariation_eq, hc, ha] at h1
    exact abelian_coefficient_eq_zero (by push_cast at h1 ⊢; exact h1)
  · intro hy X L e H
    have hy' : (yl : ℂ) + ye - yH = 0 := by exact_mod_cast hy
    rw [leptonVariation_eq, hy', mul_zero, zero_mul]

/-! ### The hypercharges -/

/-- The three couplings to a Higgs doublet of hypercharge `yH` are gauge invariant. -/
structure IsYukawaCharged (h : Hypercharges) (yH : ℝ) : Prop where
  /-- Coupling of the up quarks. -/
  up : h.q + h.u + yH = 0
  /-- Coupling of the down quarks. -/
  down : h.q + h.d - yH = 0
  /-- Coupling of the electron. -/
  lepton : h.l + h.e - yH = 0

/-- **The hypercharges are fixed**: no gauge anomaly and invariant couplings leave only the
hypercharges of nature, up to the unit `y_q`. The anomaly with gravity is not needed. -/
theorem cubic_and_yukawa_iff (hN : 2 ≤ N) (yH : ℝ) :
    (∀ X, trace (smRep N h X ^ 3) = 0) ∧ IsYukawaCharged h yH ↔
      h = smHypercharges N h.q ∧ yH = N * h.q := by
  have e3 : (∀ X, trace (smRep N h X ^ 3) = 0) ↔ GaugeAnomalyEquations N h 0 := by
    rw [← cubic_nuRep_iff hN]
    refine forall_congr' fun X => ?_
    rw [trace_nuRep_pow_three, ofReal_zero, zero_pow three_ne_zero, mul_zero, add_zero]
  rw [e3]
  obtain ⟨q, u, d, l, e⟩ := h
  simp only [smHypercharges, Hypercharges.mk.injEq, true_and]
  constructor
  · rintro ⟨⟨-, hw, h3⟩, ⟨hu, hd, hl⟩⟩
    dsimp only at hw h3 hu hd hl
    have el : l = -(N * q) := by linear_combination hw
    have eu : u = -q - yH := by linear_combination hu
    have ed : d = yH - q := by linear_combination hd
    have ee : e = yH + N * q := by linear_combination hl - el
    have key : (yH - N * q) ^ 3 = 0 := by
      rw [el, eu, ed, ee] at h3
      linear_combination h3
    have eH : yH = N * q := sub_eq_zero.1 (eq_zero_of_pow_eq_zero key)
    refine ⟨⟨?_, ?_, el, ?_⟩, eH⟩
    · rw [eu, eH]
      ring
    · rw [ed, eH]
      ring
    · rw [ee, eH]
      ring
  · rintro ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> ring

/-- With invariant couplings, anomaly freedom holds exactly for the hypercharges of nature. -/
theorem isAnomalyFree_and_yukawa_iff (hN : 2 ≤ N) (yH : ℝ) :
    IsAnomalyFree (smRep N h) ∧ IsYukawaCharged h yH ↔
      h = smHypercharges N h.q ∧ yH = N * h.q := by
  constructor
  · rintro ⟨ha, hy⟩
    exact (cubic_and_yukawa_iff hN yH).1 ⟨ha.cubic, hy⟩
  · intro hs
    refine ⟨?_, ((cubic_and_yukawa_iff hN yH).2 hs).2⟩
    rw [isAnomalyFree_smRep_iff hN, hs.1]
    simp only [smHypercharges]
    exact ⟨trivial, trivial, by ring, Or.inr (Or.inl trivial)⟩

/-- With a right-handed neutrino and its coupling `y_l + y_ν + y_H = 0`, a second parameter is
left: the hypercharge of `ν^c` is `N y_q - y_H`. -/
theorem isAnomalyFree_yukawa_nu_iff (hN : 2 ≤ N) (yH : ℝ) :
    IsAnomalyFree (nuRep N h ν) ∧ IsYukawaCharged h yH ∧ h.l + ν + yH = 0 ↔
      h = ⟨h.q, -h.q - yH, yH - h.q, -(N * h.q), yH + N * h.q⟩ ∧ ν = N * h.q - yH := by
  rw [isAnomalyFree_nuRep_iff hN]
  obtain ⟨q, u, d, l, e⟩ := h
  simp only [Hypercharges.mk.injEq, true_and]
  constructor
  · rintro ⟨⟨el, -, -, -⟩, ⟨hu, hd, hl⟩, hn⟩
    dsimp only at el hu hd hl hn
    refine ⟨⟨?_, ?_, el, ?_⟩, ?_⟩
    · linear_combination hu
    · linear_combination hd
    · linear_combination hl - el
    · linear_combination hn - el
  · rintro ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
    refine ⟨⟨rfl, by ring, by ring, Or.inr (Or.inl (by ring))⟩,
      ⟨by ring, by ring, by ring⟩, by ring⟩

/-- A Majorana mass term `ν^c ν^c` is invariant under `u(1)` only if `ν^c` has no
hypercharge. -/
theorem majorana_invariant_iff (ν : ℝ) :
    (∀ (X : GaugeLie N) (n : Fin 1 → ℂ),
        (phaseRep N (Fin 1) ν X *ᵥ n) 0 * n 0 + n 0 * (phaseRep N (Fin 1) ν X *ᵥ n) 0 = 0)
      ↔ ν = 0 := by
  have key : ∀ (X : GaugeLie N) (n : Fin 1 → ℂ),
      (phaseRep N (Fin 1) ν X *ᵥ n) 0 = I * ν * abelian X * n 0 := fun X n => by
    rw [phaseRep_apply, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
  simp only [key]
  constructor
  · intro hv
    have h1 := hv (0, 0, 1) (fun _ => 1)
    have ha : abelian (N := N) (0, 0, 1) = 1 := rfl
    simpa [ha, ← two_mul, I_ne_zero] using h1
  · rintro rfl X n
    simp

end PhysicsMath.ParticlePhysics.Anomalies
