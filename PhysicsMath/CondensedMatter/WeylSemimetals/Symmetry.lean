module

public import PhysicsMath.CondensedMatter.WeylSemimetals.NielsenNinomiya

/-!
# Time reversal, inversion and Weyl points

If `d(-k) = S d(k)` with a constant matrix `S`, then a Weyl point at `q` has a partner at `-q`
with the chirality `-sign (det S) χ(q)`.

* Time reversal of spinless particles, `H(-k) = conj H(k)`, has `S = diag(1, -1, 1)`: the partner
  has **the same** chirality. There is no Weyl point at the momenta with `q ≡ -q` modulo the
  periods, so together with the theorem of Nielsen and Ninomiya the number of Weyl points in the
  Brillouin zone is **divisible by four**.
* Inversion, `H(-k) = σ_z H(k) σ_z`, has `S = diag(-1, -1, 1)`: the partner has **the opposite**
  chirality.
* With both symmetries the coefficient of `σ_x` vanishes identically: there is no Weyl point at
  all, so a Weyl semimetal breaks one of the two.

## Physical assumptions
Non-interacting electrons in a given two-band Bloch Hamiltonian `d₀ + d·σ` with the stated
symmetry. The action of time reversal is the one for spinless particles (complex conjugation), and
inversion acts on the two orbitals by `σ_z`.

## Main definitions
- `timeReversalSign`, `inversionSign`

## Main results
- `symmetry_timeReversal`, `symmetry_inversion`: what the symmetries of `H` say about `d`
- `isWeylPoint_neg`
- `chirality_neg_of_timeReversal`, `chirality_neg_of_inversion`
- `four_dvd_card_nodes`
- `not_isWeylPoint_of_timeReversal_inversion`

## Not covered
Spinful time reversal with Kramers degeneracy, which needs four bands for the pairs at `q ≡ -q`;
crystalline symmetries.

## References
- X. Wan, A. M. Turner, A. Vishwanath, S. Y. Savrasov, *Topological semimetal and Fermi-arc
  surface states in the electronic structure of pyrochlore iridates*, Phys. Rev. B **83**, 205101
  (2011)
- N. P. Armitage, E. J. Mele, A. Vishwanath, *Weyl and Dirac semimetals in three-dimensional
  solids*, Rev. Mod. Phys. **90**, 015001 (2018)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.WeylSemimetals

open Matrix Complex Set PhysicsMath.Mathematics PhysicsMath.CondensedMatter.ChernInsulators
open scoped ComplexConjugate

variable {d₀ : (Fin 3 → ℝ) → ℝ} {d : (Fin 3 → ℝ) → Fin 3 → ℝ} {q : Fin 3 → ℝ}

/-- The action `diag(1, -1, 1)` of complex conjugation on `d`. -/
def timeReversalSign : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, -1, 1]

/-- The action `diag(-1, -1, 1)` of `σ_z` on `d`. -/
def inversionSign : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![-1, -1, 1]

private theorem vector_eq_of_hamiltonian_eq {k k' : Fin 3 → ℝ} {d₀' : (Fin 3 → ℝ) → ℝ}
    {d' : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (h : weylHamiltonian d₀ d k = weylHamiltonian d₀' d' k') : d k = d' k' := by
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) h
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h
  simp [weylHamiltonian, sigmaDot_eq_of] at h00 h11 h10
  have h0 := congrArg re h10
  have h1 := congrArg im h10
  have h00' := congrArg re h00
  have h11' := congrArg re h11
  simp at h0 h1 h00' h11'
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · change d k 2 = d' k' 2
    linarith

/-- **Time reversal** `H(-k) = conj H(k)` means `d(-k) = diag(1, -1, 1) d(k)`. -/
theorem symmetry_timeReversal
    (h : ∀ k, weylHamiltonian d₀ d (-k) = (weylHamiltonian d₀ d k).map conj) (k : Fin 3 → ℝ) :
    d (-k) = timeReversalSign *ᵥ d k := by
  have e : (weylHamiltonian d₀ d k).map conj
      = weylHamiltonian d₀ (fun p => timeReversalSign *ᵥ d p) k := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weylHamiltonian, sigmaDot_eq_of, timeReversalSign, mulVec_diagonal, sub_eq_add_neg]
  exact vector_eq_of_hamiltonian_eq (d' := fun p => timeReversalSign *ᵥ d p) (k' := k)
    ((h k).trans e)

/-- **Inversion** `H(-k) = σ_z H(k) σ_z` means `d(-k) = diag(-1, -1, 1) d(k)`. -/
theorem symmetry_inversion
    (h : ∀ k, weylHamiltonian d₀ d (-k)
      = !![1, 0; 0, -1] * weylHamiltonian d₀ d k * !![1, 0; 0, -1]) (k : Fin 3 → ℝ) :
    d (-k) = inversionSign *ᵥ d k := by
  have e : !![1, 0; 0, -1] * weylHamiltonian d₀ d k * !![1, 0; 0, -1]
      = weylHamiltonian d₀ (fun p => inversionSign *ᵥ d p) k := by
    have key : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
        !![1, 0; 0, -1] * M * !![1, 0; 0, -1] = !![M 0 0, -M 0 1; -M 1 0, M 1 1] := by
      intro M
      conv_lhs => rw [eta_fin_two M]
      simp
    rw [key]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weylHamiltonian, sigmaDot_eq_of, inversionSign, mulVec_diagonal, sub_eq_add_neg,
        add_comm]
  exact vector_eq_of_hamiltonian_eq (d' := fun p => inversionSign *ᵥ d p) (k' := k)
    ((h k).trans e)

private theorem det_eq_zero_of_row {f : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ} (h : ∀ v, f v 0 = 0) :
    f.det = 0 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  exact det_eq_zero_of_row_eq_zero 0 fun j => by
    rw [LinearMap.toMatrix'_apply]
    exact h _

private theorem det_fderiv_neg {S : Matrix (Fin 3) (Fin 3) ℝ} (h : ∀ k, d (-k) = S *ᵥ d k)
    (hq : DifferentiableAt ℝ d q) : (fderiv ℝ d (-q)).det = -(S.det * (fderiv ℝ d q).det) := by
  have h1 : HasFDerivAt d
      (S.mulVecLin.toContinuousLinearMap.comp
        ((fderiv ℝ d q).comp (-ContinuousLinearMap.id ℝ (Fin 3 → ℝ)))) (-q) := by
    have e : d = fun x => S.mulVecLin.toContinuousLinearMap (d (-x)) := by
      funext x
      have := h (-x)
      rwa [neg_neg] at this
    have hd : HasFDerivAt d (fderiv ℝ d q) (- -q) := by
      rw [neg_neg]
      exact hq.hasFDerivAt
    have := S.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp (-q)
      (hd.comp (-q) (hasFDerivAt_id (-q)).neg)
    rwa [show ⇑S.mulVecLin.toContinuousLinearMap ∘ d ∘ Neg.neg = d from e.symm] at this
  have h3 : fderiv ℝ d (-q) = -(S.mulVecLin.toContinuousLinearMap.comp (fderiv ℝ d q)) := by
    rw [h1.fderiv, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.comp_neg]
  rw [h3, ContinuousLinearMap.det, ContinuousLinearMap.det,
    ContinuousLinearMap.toLinearMap_neg, ← neg_one_smul ℝ, LinearMap.det_smul,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, Module.finrank_fin_fun,
    LinearMap.coe_toContinuousLinearMap, det_mulVecLin]
  ring

/-- A symmetry `d(-k) = S d(k)` gives every Weyl point `q` a partner at `-q`, with the chirality
`-sign (det S) χ(q)`. -/
theorem isWeylPoint_neg {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.det ≠ 0)
    (h : ∀ k, d (-k) = S *ᵥ d k) (hq : IsWeylPoint d q) :
    IsWeylPoint d (-q)
      ∧ chirality d (-q) = -(SignType.sign S.det : ℝ) * chirality d q := by
  have e := det_fderiv_neg h hq.differentiableAt
  refine ⟨⟨by rw [h, hq.zero, mulVec_zero], ?_⟩, ?_⟩
  · rw [e, neg_ne_zero]
    exact mul_ne_zero hS hq.det_ne_zero
  · rw [chirality, chirality, e, Left.sign_neg, sign_mul, SignType.coe_neg, SignType.coe_mul,
      neg_mul]

/-- With time reversal the partner has the same chirality. -/
theorem chirality_neg_of_timeReversal (h : ∀ k, d (-k) = timeReversalSign *ᵥ d k)
    (hq : IsWeylPoint d q) : IsWeylPoint d (-q) ∧ chirality d (-q) = chirality d q := by
  have hS : timeReversalSign.det = -1 := by
    simp [timeReversalSign, det_diagonal, Fin.prod_univ_three]
  have := isWeylPoint_neg (by rw [hS]; norm_num) h hq
  rwa [hS, Left.sign_neg, sign_one, SignType.coe_neg_one, neg_neg, one_mul] at this

/-- With inversion symmetry the partner has the opposite chirality. -/
theorem chirality_neg_of_inversion (h : ∀ k, d (-k) = inversionSign *ᵥ d k)
    (hq : IsWeylPoint d q) : IsWeylPoint d (-q) ∧ chirality d (-q) = -chirality d q := by
  have hS : inversionSign.det = 1 := by
    simp [inversionSign, det_diagonal, Fin.prod_univ_three]
  have := isWeylPoint_neg (by rw [hS]; norm_num) h hq
  rwa [hS, sign_one, SignType.coe_one, neg_one_mul] at this

/-- **With time reversal and inversion there is no Weyl point.** -/
theorem not_isWeylPoint_of_timeReversal_inversion
    (ht : ∀ k, d (-k) = timeReversalSign *ᵥ d k) (hi : ∀ k, d (-k) = inversionSign *ᵥ d k)
    (q : Fin 3 → ℝ) : ¬IsWeylPoint d q := by
  intro hq
  have h0 : ∀ k, d k 0 = 0 := by
    intro k
    have e := congrFun ((ht k).symm.trans (hi k)) 0
    simp only [timeReversalSign, inversionSign, mulVec_diagonal, cons_val_zero, one_mul,
      neg_one_mul] at e
    linarith
  refine hq.det_ne_zero (det_eq_zero_of_row ?_)
  have hrow : ∀ v, fderiv ℝ d q v 0 = 0 := by
    intro v
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt.comp q
      hq.differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun k => d k 0) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) q := by
      simp only [h0]
      exact hasFDerivAt_const _ _
    exact congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L v) (h1.unique h2)
  exact hrow

/-! ### The number of Weyl points with time reversal -/

/-- A momentum with `2q` a reciprocal lattice vector carries no Weyl point. -/
private theorem not_isWeylPoint_of_invariant {G : Fin 3 → ℝ} (hG : ∀ i, 0 < G i)
    (hp : IsBoxPeriodic G d) (ht : ∀ k, d (-k) = timeReversalSign *ᵥ d k)
    (h : boxReduce hG (-q) = q) : ¬IsWeylPoint d q := by
  intro hq
  have hper : ∀ x, d (x - (q + q)) = d x := by
    have e := sum_single_toIcoDiv hG (-q)
    rw [h, ← eq_sub_iff_add_eq', ← neg_add'] at e
    have hP := hp.periodic_sum_zsmul fun i => toIcoDiv (hG i) 0 ((-q) i)
    rw [e] at hP
    intro x
    rw [sub_eq_add_neg]
    exact hP x
  have heven : ∀ v, d (q + -v) 0 = d (q + v) 0 := by
    intro v
    have e := congrFun (ht (q + v)) 0
    simp only [timeReversalSign, mulVec_diagonal, cons_val_zero, one_mul] at e
    rw [← e, ← hper (q + -v)]
    congr 2
    abel
  -- the first component is even about `q`, so its derivative vanishes there
  have h1 : HasFDerivAt (fun v => d (q + v) 0)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp (fderiv ℝ d q))
      0 := by
    have hd : HasFDerivAt d (fderiv ℝ d q) (q + 0) := by
      rw [add_zero]
      exact hq.differentiableAt.hasFDerivAt
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt.comp 0
      (hd.comp 0 ((hasFDerivAt_id (0 : Fin 3 → ℝ)).const_add q))
  have h2 : HasFDerivAt (fun v => d (q + v) 0)
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp (fderiv ℝ d q)).comp
        (-ContinuousLinearMap.id ℝ (Fin 3 → ℝ))) 0 := by
    have h1' : HasFDerivAt (fun v => d (q + v) 0)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp (fderiv ℝ d q))
        (-0) := by
      rw [neg_zero]
      exact h1
    have := h1'.comp 0 (hasFDerivAt_id (0 : Fin 3 → ℝ)).neg
    rwa [show (fun v => d (q + v) 0) ∘ Neg.neg = fun v => d (q + v) 0 from funext heven] at this
  refine hq.det_ne_zero (det_eq_zero_of_row fun v => ?_)
  have h3 := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L v) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply,
    ContinuousLinearMap.id_apply, map_neg] at h3
  exact CharZero.eq_neg_self_iff.1 h3

/-- **With time reversal the number of Weyl points in the Brillouin zone is divisible by four.** -/
theorem four_dvd_card_nodes {G : Fin 3 → ℝ} (hG : ∀ i, 0 < G i) (hd : ContDiff ℝ 2 d)
    (hp : IsBoxPeriodic G d) (ht : ∀ k, d (-k) = timeReversalSign *ᵥ d k)
    (h : ∀ k, d k = 0 → IsWeylPoint d k) {Z : Finset (Fin 3 → ℝ)}
    (hZ : ∀ z, z ∈ Z ↔ z ∈ periodBox G ∧ d z = 0) : 4 ∣ Z.card := by
  rw [card_nodes_eq_two_mul hG hd hp h hZ]
  refine Nat.mul_dvd_mul_left 2 (even_iff_two_dvd.1 ?_)
  set P := Z.filter fun z => chirality d z = 1 with hP
  -- the partner of a node in the box
  set τ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun z => boxReduce hG (-z) with hτ
  have hmem : ∀ z ∈ P, τ z ∈ P := by
    intro z hz
    rw [hP, Finset.mem_filter] at hz ⊢
    have hw := h z ((hZ z).1 hz.1).2
    obtain ⟨hn, hc⟩ := chirality_neg_of_timeReversal ht hw
    refine ⟨(hZ _).2 ⟨boxReduce_mem hG _, (hp.apply_boxReduce hG _).trans hn.zero⟩, ?_⟩
    rw [← hz.2, ← hc, chirality, chirality, hτ]
    simp only [hp.fderiv.apply_boxReduce hG]
  have hinv : ∀ z ∈ P, τ (τ z) = z := by
    intro z hz
    have hzZ := (hZ z).1 (Finset.mem_filter.1 hz).1
    have e : -(boxReduce hG (-z))
        = z + ∑ i, toIcoDiv (hG i) 0 ((-z) i) • Pi.single i (G i) := by
      have := sum_single_toIcoDiv hG (-z)
      rw [← eq_sub_iff_add_eq] at this
      rw [this]
      abel
    have hper : IsBoxPeriodic G (boxReduce hG) := by
      intro i x
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp only [boxReduce, Pi.add_apply, Pi.single_eq_same]
        exact toIcoMod_periodic (hG j) 0 (x j)
      · simp only [boxReduce, Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]
    change boxReduce hG (-(boxReduce hG (-z))) = z
    rw [e, hper.periodic_sum_zsmul, boxReduce_of_mem hG hzZ.1]
  have hfix : ∀ z ∈ P, τ z ≠ z := by
    intro z hz hfz
    have hzZ := (hZ z).1 (Finset.mem_filter.1 hz).1
    exact not_isWeylPoint_of_invariant hG hp ht hfz (h z hzZ.2)
  have key : ∑ _z ∈ P, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun z _ => τ z) (fun _ _ => by decide) (fun z hz _ => hfix z hz)
      hmem hinv
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff_even] at key
  exact key

end PhysicsMath.CondensedMatter.WeylSemimetals
