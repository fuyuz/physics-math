module

public import PhysicsMath.CondensedMatter.ChargePumps.Basic

/-!
# The pumped integer does not change while the gap stays open

Along a family of pumps `H (x, k, λ)` that depends continuously, together with its first
derivatives in `(k, λ)`, on a parameter `x` in a connected set, and keeps a gap at `μ(x)`, the
Chern number of the filled states, and therefore the charge pumped per cycle by slow driving, is
constant.

## Physical assumptions
None beyond the description of the system, see `ChargePumps/Basic.lean`.

## Main results
- `chernNumber_filledBand_eq_of_continuousOn`: **robustness** of the pumped integer

## References
- D. J. Thouless, *Quantization of particle transport*, Phys. Rev. B **27**, 6083 (1983)
-/

@[expose] public section

open Matrix Set
open scoped Real

namespace PhysicsMath.CondensedMatter.ChargePumps

open PhysicsMath.QuantumMechanics.AdiabaticTheorem PhysicsMath.StatisticalMechanics.LinearResponse
open PhysicsMath.CondensedMatter.ChernInsulators PhysicsMath.Mathematics

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The derivative of the projection on the filled states solves `[H, ∂P] = [P, ∂H]`. -/
private theorem toOp_matrixDeriv_filledBand {H : ℝ × ℝ → Matrix n n ℂ} {μ : ℝ}
    (hH : IsGappedHamiltonian H μ) (e q : ℝ × ℝ) :
    toOp (matrixDeriv e hH.filledBand q)
      = offDiagonalSolution (toOp (H q)) (toOp (hH.filledBand q))
        (toOp (hH.filledBand q) * toOp (matrixDeriv e H q)
          - toOp (matrixDeriv e H q) * toOp (hH.filledBand q)) := by
  have hs := isSeparatedBands hH
  have hB : IsBlockSeparated (toOp (H q)) (toOp (hH.filledBand q)) := hs.isBlockSeparated q
  have hP : fderiv ℝ (bandOperator hH) q e = toOp (matrixDeriv e hH.filledBand q) :=
    fderiv_toOp (fun i j => (hH.isBand.smooth q).differentiableAt two_ne_zero i j) e
  have hK : fderiv ℝ (fun q => (blochObservable hH q :
        EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)) q e = toOp (matrixDeriv e H q) :=
    fderiv_toOp (fun i j => (hH.smooth q).differentiableAt two_ne_zero i j) e
  have h1 := hs.deriv_comm e q
  have h2 := hs.deriv_P_eq e q
  rw [hP, hK] at h1
  rw [hP] at h2
  change _ * toOp (hH.filledBand q) + toOp (H q) * _ = _ * toOp (H q)
    + toOp (hH.filledBand q) * _ at h1
  change _ = _ * toOp (hH.filledBand q) + toOp (hH.filledBand q) * _ at h2
  set P := toOp (hH.filledBand q)
  set K := toOp (H q)
  set P' := toOp (matrixDeriv e hH.filledBand q)
  set K' := toOp (matrixDeriv e H q)
  have hPP : P * P = P := hB.idem.eq
  have hD : offDiagonalPart P (P * K' - K' * P) = P * K' - K' * P := by
    have e1 : P * ((P * K' - K' * P) * (1 - P)) = P * K' - P * K' * P := by
      simp only [sub_mul, mul_sub, mul_one, ← mul_assoc, hPP]
      simp only [mul_assoc, hPP]
      abel
    have e2 : (1 - P) * ((P * K' - K' * P) * P) = -(K' * P - P * K' * P) := by
      simp only [sub_mul, mul_sub, one_mul, mul_assoc, hPP]
      simp only [← mul_assoc, hPP]
      abel
    rw [offDiagonalPart_apply, e1, e2]
    abel
  have hY := hB.commutator_offDiagonalSolution hD
  have hD' : K * P' - P' * K = P * K' - K' * P := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm, h1, add_comm]
  have hP' : offDiagonalPart P P' = P' := offDiagonalPart_deriv hB.idem h2
  set Y := offDiagonalSolution K P (P * K' - K' * P) with hYdef
  have hZ : Commute K (P' - Y) := by
    rw [commute_iff_eq, ← sub_eq_zero, mul_sub, sub_mul]
    have : K * P' - K * Y - (P' * K - Y * K) = (K * P' - P' * K) - (K * Y - Y * K) := by abel
    rw [this, hD', hY, sub_self]
  have hZo : offDiagonalPart P (P' - Y) = P' - Y := by
    rw [map_sub, hP', hYdef, offDiagonalSolution, offDiagonalPart_offDiagonalPart hB.idem]
  have h0 : P' - Y = 0 := by
    refine hB.separated _ hZ ?_ ?_
    · rw [← hZo]
      exact mul_offDiagonalPart_mul hB.idem _
    · rw [← hZo]
      exact compl_mul_offDiagonalPart_mul_compl hB.idem _
  exact sub_eq_zero.1 h0

variable {X : Type*} [TopologicalSpace X] {s : Set X} {H : X → ℝ × ℝ → Matrix n n ℂ} {μ : X → ℝ}

/-- The projection on the filled states depends continuously on the Hamiltonian. -/
private theorem continuousOn_filledBand (hH : ∀ x, IsGappedHamiltonian (H x) (μ x))
    (hμ : ContinuousOn μ s)
    (h0 : ∀ i j, ContinuousOn (fun z : X × (ℝ × ℝ) => H z.1 z.2 i j) (s ×ˢ univ)) (i j : n) :
    ContinuousOn (fun z : X × (ℝ × ℝ) => (hH z.1).filledBand z.2 i j) (s ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  set B : (s ×ˢ (univ : Set (ℝ × ℝ)) : Set (X × (ℝ × ℝ))) → Matrix n n ℂ := fun z =>
    H z.1.1 z.1.2 - (μ z.1.1 : ℂ) • 1 with hB
  have hμ' : Continuous fun z : (s ×ˢ (univ : Set (ℝ × ℝ)) : Set (X × (ℝ × ℝ))) => μ z.1.1 :=
    hμ.comp_continuous (continuous_fst.comp continuous_subtypeVal) fun z => z.2.1
  have hBc : Continuous B := by
    refine (continuous_matrix fun a b => ?_).sub
      ((Complex.continuous_ofReal.comp hμ').smul continuous_const)
    exact (h0 a b).domRestrict
  have hdet : ∀ z θ, (signDenominator (B z) θ).det ≠ 0 := fun z θ =>
    (spectralProjection_eq_integral ((hH z.1.1).isHermitian z.1.2) ((hH z.1.1).gap z.1.2)).1 θ
  have hD : Continuous fun p : (s ×ˢ (univ : Set (ℝ × ℝ)) : Set (X × (ℝ × ℝ))) × ℝ =>
      signDenominator (B p.1) p.2 := by
    have hB' : Continuous fun p : (s ×ˢ (univ : Set (ℝ × ℝ)) : Set (X × (ℝ × ℝ))) × ℝ =>
        B p.1 := hBc.comp continuous_fst
    have hc : Continuous fun p : (s ×ˢ (univ : Set (ℝ × ℝ)) : Set (X × (ℝ × ℝ))) × ℝ =>
        ((Real.cos p.2 ^ 2 : ℝ) : ℂ) := by fun_prop
    have hs' : Continuous fun p : (s ×ˢ (univ : Set (ℝ × ℝ)) : Set (X × (ℝ × ℝ))) × ℝ =>
        ((Real.sin p.2 ^ 2 : ℝ) : ℂ) := by fun_prop
    exact (hc.smul (hB'.matrix_mul hB')).add (hs'.smul continuous_const)
  have hinv : Continuous fun p : (s ×ˢ (univ : Set (ℝ × ℝ)) : Set (X × (ℝ × ℝ))) × ℝ =>
      (signDenominator (B p.1) p.2)⁻¹ := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    refine (continuousAt_matrix_inv _ ?_).comp hD.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hdet p.1 p.2)
  have hG : Continuous fun p : (s ×ˢ (univ : Set (ℝ × ℝ)) : Set (X × (ℝ × ℝ))) × ℝ =>
      (B p.1 * (signDenominator (B p.1) p.2)⁻¹) i j :=
    ((hBc.comp continuous_fst).matrix_mul hinv).matrix_elem i j
  have hI := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z θ => (B z * (signDenominator (B z) θ)⁻¹) i j) hG 0 (π / 2)
    (μ := MeasureTheory.volume)
  have e : ((s ×ˢ (univ : Set (ℝ × ℝ))).domRestrict
        fun z : X × (ℝ × ℝ) => (hH z.1).filledBand z.2 i j)
      = fun z => (2 : ℂ)⁻¹ * ((1 : Matrix n n ℂ) i j - (2 / π : ℂ)
        * ∫ θ in (0 : ℝ)..π / 2, (B z * (signDenominator (B z) θ)⁻¹) i j) :=
    funext fun z => (spectralProjection_eq_integral ((hH z.1.1).isHermitian z.1.2)
      ((hH z.1.1).gap z.1.2)).2 i j
  rw [e]
  exact continuous_const.mul (continuous_const.sub (continuous_const.mul hI))

private theorem continuousOn_toOp {Y : Type*} [TopologicalSpace Y] {t : Set Y}
    {M : Y → Matrix n n ℂ} (hM : ∀ i j, ContinuousOn (fun z => M z i j) t) :
    ContinuousOn (fun z => toOp (M z)) t := by
  have h : ContinuousOn (fun z => fun i j => M z i j) t :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => hM i j
  exact ((LinearMap.toContinuousLinearMap
    ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n)).toAlgEquiv.toLinearEquiv.toLinearMap
      ∘ₗ (Matrix.ofLinearEquiv ℂ).toLinearMap)).continuous.comp_continuousOn h :)

private theorem continuousOn_entry {Y : Type*} [TopologicalSpace Y] {t : Set Y}
    {M : Y → Matrix n n ℂ} (hM : ContinuousOn (fun z => toOp (M z)) t) (i j : n) :
    ContinuousOn (fun z => M z i j) t := by
  obtain ⟨L, hL⟩ : ∃ L : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) →ₗ[ℂ] ℂ,
      ∀ N : Matrix n n ℂ, L (toOp N) = N i j :=
    ⟨(Matrix.entryLinearMap ℂ ℂ i j) ∘ₗ
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n)).symm.toAlgEquiv.toLinearEquiv.toLinearMap,
      fun N => congrFun (congrFun
        ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n)).symm_apply_apply N) i) j⟩
  exact ((LinearMap.toContinuousLinearMap L).continuous.comp_continuousOn hM).congr
    fun z _ => (hL (M z)).symm

/-- Robustness for a family that has a gap at every parameter. -/
private theorem chernNumber_filledBand_eq_of_forall (hs : IsPreconnected s)
    (hH : ∀ x, IsGappedHamiltonian (H x) (μ x)) (hμ : ContinuousOn μ s)
    (h0 : ∀ i j, ContinuousOn (fun z : X × (ℝ × ℝ) => H z.1 z.2 i j) (s ×ˢ univ))
    (h1 : ∀ i j, ContinuousOn (fun z : X × (ℝ × ℝ) => matrixDeriv (1, 0) (H z.1) z.2 i j)
      (s ×ˢ univ))
    (h2 : ∀ i j, ContinuousOn (fun z : X × (ℝ × ℝ) => matrixDeriv (0, 1) (H z.1) z.2 i j)
      (s ×ˢ univ))
    {a b : X} (ha : a ∈ s) (hb : b ∈ s) :
    chernNumber (hH a).filledBand = chernNumber (hH b).filledBand := by
  have hP := continuousOn_filledBand hH hμ h0
  have hd : ∀ e : ℝ × ℝ,
      (∀ i j, ContinuousOn (fun z : X × (ℝ × ℝ) => matrixDeriv e (H z.1) z.2 i j) (s ×ˢ univ)) →
      ∀ i j, ContinuousOn
        (fun z : X × (ℝ × ℝ) => matrixDeriv e (hH z.1).filledBand z.2 i j) (s ×ˢ univ) := by
    intro e he i j
    refine continuousOn_entry (M := fun z : X × (ℝ × ℝ) =>
      matrixDeriv e (hH z.1).filledBand z.2) ?_ i j
    exact continuousOn_offDiagonalSolution
      (fun z _ => (isSeparatedBands (hH z.1)).isBlockSeparated z.2)
      (continuousOn_toOp h0) (continuousOn_toOp hP) (continuousOn_toOp he)
      (fun z _ => toOp_matrixDeriv_filledBand (hH z.1) e z.2)
  exact chernNumber_eq_of_continuousOn hs (fun x _ => (hH x).isBand) hP (hd _ h1) (hd _ h2) ha hb

/-- **Robustness**: along a family of gapped pumps which, together with the first derivatives of the
Hamiltonian in `(k, λ)`, depends continuously on a parameter in a connected set, the Chern number of
the filled states is constant. By `exists_abs_transportedCharge_sub_chernNumber_le` this is the
charge pumped per cycle. -/
theorem chernNumber_filledBand_eq_of_continuousOn (hs : IsPreconnected s)
    (hH : ∀ x ∈ s, IsGappedHamiltonian (H x) (μ x)) (hμ : ContinuousOn μ s)
    (h0 : ∀ i j, ContinuousOn (fun z : X × (ℝ × ℝ) => H z.1 z.2 i j) (s ×ˢ univ))
    (h1 : ∀ i j, ContinuousOn (fun z : X × (ℝ × ℝ) => matrixDeriv (1, 0) (H z.1) z.2 i j)
      (s ×ˢ univ))
    (h2 : ∀ i j, ContinuousOn (fun z : X × (ℝ × ℝ) => matrixDeriv (0, 1) (H z.1) z.2 i j)
      (s ×ˢ univ))
    {a b : X} (ha : a ∈ s) (hb : b ∈ s) :
    chernNumber (hH a ha).filledBand = chernNumber (hH b hb).filledBand := by
  -- the family restricted to `s`
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs
  have hc : Continuous fun z : s × (ℝ × ℝ) => ((z.1 : X), z.2) := by fun_prop
  have hm : MapsTo (fun z : s × (ℝ × ℝ) => ((z.1 : X), z.2)) (univ ×ˢ univ) (s ×ˢ univ) :=
    fun z _ => ⟨z.1.2, mem_univ _⟩
  have key : ∀ (H' : s → ℝ × ℝ → Matrix n n ℂ) (μ' : s → ℝ)
      (hH' : ∀ x, IsGappedHamiltonian (H' x) (μ' x)), Continuous μ' →
      (∀ i j, ContinuousOn (fun z : s × (ℝ × ℝ) => H' z.1 z.2 i j) (univ ×ˢ univ)) →
      (∀ i j, ContinuousOn (fun z : s × (ℝ × ℝ) => matrixDeriv (1, 0) (H' z.1) z.2 i j)
        (univ ×ˢ univ)) →
      (∀ i j, ContinuousOn (fun z : s × (ℝ × ℝ) => matrixDeriv (0, 1) (H' z.1) z.2 i j)
        (univ ×ˢ univ)) →
      ∀ x y, chernNumber (hH' x).filledBand = chernNumber (hH' y).filledBand :=
    fun _ _ hH' hμ' h0' h1' h2' x y =>
      chernNumber_filledBand_eq_of_forall isPreconnected_univ hH' hμ'.continuousOn h0' h1' h2'
        (mem_univ x) (mem_univ y)
  exact key (fun x => H x) (fun x => μ x) (fun x => hH x x.2) hμ.domRestrict
    (fun i j => (h0 i j).comp hc.continuousOn hm) (fun i j => (h1 i j).comp hc.continuousOn hm)
    (fun i j => (h2 i j).comp hc.continuousOn hm) ⟨a, ha⟩ ⟨b, hb⟩

end PhysicsMath.CondensedMatter.ChargePumps
