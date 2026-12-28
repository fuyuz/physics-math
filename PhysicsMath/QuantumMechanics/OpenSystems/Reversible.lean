module

public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.LinearAlgebra.Center
public import PhysicsMath.QuantumMechanics.MixedStates.VonNeumann
public import PhysicsMath.QuantumMechanics.OpenSystems.GKSL

/-!
# Closed systems: reversible evolutions are unitary

An evolution without memory can be undone, each `f t` by some physical operation, exactly if its
generator is `𝓛 ρ = -i [K, ρ]`. Then `f t ρ = U t ρ (U t)†` with `U t = exp (-itK)`, the state of
a pure state is given by the Schrödinger equation with the Hamiltonian `K`, and the density
operator obeys von Neumann's equation. So the Schrödinger equation is the special case of an
evolution without memory in which no information is lost.

## Main results
- `exists_unitary_of_recovery`: a physical operation that some physical operation undoes is unitary
- `reversible_iff`: **reversible evolutions are exactly the unitary ones**
- `isSchrodingerEvolution_propagator`, `eq_propagator`: for a bounded Hamiltonian the solutions of
  the Schrödinger equation are exactly `e^{-itH/ħ} ψ(0)`, in any dimension
- `IsGenerator.schrodinger`: the link with the Schrödinger equation

## References
- H.-P. Breuer, F. Petruccione, *The Theory of Open Quantum Systems* (2002), §3.1
-/

@[expose] public section

open NormedSpace Filter Set InnerProductSpace
open scoped Topology NNReal TensorProduct InnerProductSpace ComplexConjugate

namespace PhysicsMath.QuantumMechanics.OpenSystems

open Composite Foundations MixedStates MixedStates.DensityOperator Channels Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {f : ℝ≥0 → DensityOperator H → DensityOperator H}

/-! ### A reversible operation is unitary -/

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
/-- If a mixture of the vectors `A k v` is the pure state of `v`, every `A k v` is a multiple of
`v`. -/
private theorem not_linearIndependent_of_sum_rankOne {ι : Type*} [Fintype ι] {u : ι → H} {v : H}
    (h : ∑ k, rankOne ℂ (u k) (u k) = rankOne ℂ v v) (k : ι) :
    ¬ LinearIndependent ℂ ![v, u k] := fun hli => by
  have hv : v ≠ 0 := hli.ne_zero 0
  set y := u k - (⟪v, u k⟫_ℂ / ⟪v, v⟫_ℂ) • v with hy
  have hyv : ⟪v, y⟫_ℂ = 0 := by
    rw [hy, inner_sub_right, inner_smul_right, div_mul_cancel₀ _ (inner_self_ne_zero.mpr hv),
      sub_self]
  have h1 := congrArg (fun T : Op H => ⟪y, T y⟫_ℂ) h
  have h2 : ∀ a : H, ⟪y, rankOne ℂ a a y⟫_ℂ = ((‖⟪a, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun a => by
    rw [rankOne_apply, inner_smul_right, ← inner_conj_symm y a, RCLike.mul_conj]
    push_cast
    rfl
  simp only [_root_.sum_apply, inner_sum, h2, hyv, norm_zero] at h1
  rw [← Complex.ofReal_sum, Complex.ofReal_inj, zero_pow two_ne_zero] at h1
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h1 k
    (Finset.mem_univ k)
  have huy : ⟪u k, y⟫_ℂ = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3)
  have h4 : ⟪y, y⟫_ℂ = 0 := by
    conv_lhs => arg 2; rw [hy]
    rw [inner_sub_left, inner_smul_left, hyv, mul_zero, sub_zero, huy]
  rw [inner_self_eq_zero, hy, sub_eq_zero] at h4
  have h5 := LinearIndependent.pair_iff.mp hli (⟪v, u k⟫_ℂ / ⟪v, v⟫_ℂ) (-1)
    (by rw [← h4, neg_one_smul, add_neg_cancel])
  exact one_ne_zero (neg_eq_zero.mp h5.2)

omit [CompleteSpace H] in
private theorem mul_eq_one_symm {a b : Op H} (h : a * b = 1) : b * a = 1 := by
  have hab : ∀ x, a (b x) = x := fun x => by
    rw [← mul_apply_eq_comp, h, one_apply_eq_self]
  have hinj : Function.Injective a :=
    (LinearMap.injective_iff_surjective (f := (a : H →ₗ[ℂ] H))).mpr fun x => ⟨b x, hab x⟩
  exact ContinuousLinearMap.ext fun x => hinj (by rw [mul_apply_eq_comp, hab, one_apply_eq_self])

/-- **A physical operation that can be undone by a physical operation is unitary.** -/
theorem exists_unitary_of_recovery {f g : DensityOperator H → DensityOperator H}
    (hf : IsPhysicalOperation f) (hg : IsPhysicalOperation g) (h : ∀ ρ, g (f ρ) = ρ) :
    ∃ U : unitary (Op H), ∀ ρ : DensityOperator H, (f ρ).op = U * ρ.op * star (U : Op H) := by
  rcases subsingleton_or_nontrivial H with _ | _
  · exact ⟨1, fun ρ => ContinuousLinearMap.ext fun x => Subsingleton.elim _ _⟩
  obtain ⟨n, V, hV, hfV⟩ := (isPhysicalOperation_iff_kraus f).mp hf
  obtain ⟨m, W, hW, hgW⟩ := (isPhysicalOperation_iff_kraus g).mp hg
  have hid : krausMap W ∘ₗ krausMap V = LinearMap.id := ext_densityOperator fun ρ => by
    rw [LinearMap.comp_apply, ← hfV, ← hgW, h, LinearMap.id_apply]
  -- every `W l V k` is a multiple of the identity
  have hscalar : ∀ l k, ∃ c : ℂ, W l * V k = c • 1 := fun l k => by
    have h1 : ∀ v : H, ¬ LinearIndependent ℂ ![v, W l (V k v)] := fun v => by
      refine not_linearIndependent_of_sum_rankOne (u := fun i : Fin m × Fin n =>
        W i.1 (V i.2 v)) (v := v) ?_ (l, k)
      have h2 := LinearMap.congr_fun hid (rankOne ℂ v v)
      simp only [LinearMap.comp_apply, LinearMap.id_apply, krausMap_apply, map_sum,
        rankOne_comp,
        comp_rankOne, ContinuousLinearMap.adjoint_adjoint] at h2
      rw [Fintype.sum_prod_type_right]
      exact h2
    obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
      (f := (W l * V k : H →ₗ[ℂ] H)) h1
    exact ⟨c, ContinuousLinearMap.coe_inj.mp hc⟩
  choose c hc using hscalar
  -- hence so is every `(V j)† V k`
  set M : Fin n → Fin n → ℂ := fun j k => ∑ l, conj (c l j) * c l k with hM
  have hVV : ∀ j k, star (V j) * V k = M j k • 1 := fun j k => by
    have hW' : ∑ l, star (W l) * W l = 1 := hW
    calc star (V j) * V k = star (V j) * (∑ l, star (W l) * W l) * V k := by rw [hW', mul_one]
      _ = ∑ l, star (W l * V j) * (W l * V k) := by
          simp only [Finset.mul_sum, Finset.sum_mul, star_mul, mul_assoc]
      _ = M j k • 1 := by
          simp only [hc, star_smul, star_one, smul_mul_smul_comm, mul_one, hM, Finset.sum_smul,
            Complex.star_def]
  have hV' : ∑ k, star (V k) * V k = 1 := hV
  obtain ⟨k₀, hk₀⟩ : ∃ k, M k k ≠ 0 := by
    by_contra h0
    push Not at h0
    simp only [hVV, h0, zero_smul, Finset.sum_const_zero] at hV'
    exact zero_ne_one hV'
  have hk₀' : V k₀ * star (V k₀) = M k₀ k₀ • 1 := by
    have h1 : ((M k₀ k₀)⁻¹ • star (V k₀)) * V k₀ = 1 := by
      rw [smul_mul_assoc, hVV, inv_smul_smul₀ hk₀]
    have h2 := mul_eq_one_symm h1
    rw [mul_smul_comm] at h2
    rw [← h2, smul_inv_smul₀ hk₀]
  set a : Fin n → ℂ := fun k => (M k₀ k₀)⁻¹ * M k₀ k with ha
  have hVk : ∀ k, V k = a k • V k₀ := fun k => by
    have h1 : (V k₀ * star (V k₀)) * V k = M k₀ k • V k₀ := by
      rw [mul_assoc, hVV, mul_smul_comm, mul_one]
    rw [hk₀', smul_mul_assoc, one_mul] at h1
    rw [ha, mul_smul, ← h1, inv_smul_smul₀ hk₀]
  set s : ℝ := ∑ k, ‖a k‖ ^ 2 with hs
  have hsum : ∀ X : Op H, ∑ k, V k * X * star (V k) = (s : ℂ) • (V k₀ * X * star (V k₀)) := by
    intro X
    rw [hs, Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => rw [hVk k]
    rw [star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.star_def,
      RCLike.mul_conj]
    push_cast
    rfl
  have hsum' : (s : ℂ) • (star (V k₀) * V k₀) = 1 := by
    rw [← hV', hs, Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_rhs => rw [hVk k]
    rw [star_smul, smul_mul_smul_comm, Complex.star_def, RCLike.conj_mul]
    push_cast
    rfl
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : conj (Real.sqrt s : ℂ) * (Real.sqrt s : ℂ) = s := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hs0]
  set U : Op H := (Real.sqrt s : ℂ) • V k₀ with hU
  have hUU : star U * U = 1 := by
    rw [hU, star_smul, smul_mul_smul_comm, Complex.star_def, hsq, hsum']
  refine ⟨⟨U, Unitary.mem_iff.mpr ⟨hUU, mul_eq_one_symm hUU⟩⟩, fun ρ => ?_⟩
  have h1 : (f ρ).op = ∑ k, V k * ρ.op * star (V k) := hfV ρ
  rw [h1, hsum]
  change (s : ℂ) • (V k₀ * ρ.op * star (V k₀)) = U * ρ.op * star U
  rw [hU, star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.star_def,
    mul_comm (Real.sqrt s : ℂ), hsq]

/-! ### Hamiltonian evolutions -/

/-- The generator `X ↦ -i [K, X]` of a closed system: the Lindblad form without jump operators. -/
noncomputable def hamiltonianGenerator (K : Op H) : SuperOp H H :=
  lindbladian K (Fin.elim0 : Fin 0 → Op H)

omit [FiniteDimensional ℂ H] in
theorem hamiltonianGenerator_apply (K X : Op H) :
    hamiltonianGenerator K X = -Complex.I • (K * X - X * K) := by
  rw [hamiltonianGenerator, lindbladian_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero]

/-- The unitary operator `exp (-itK)`. -/
noncomputable def propagator (K : Observable H) (t : ℝ) : unitary (Op H) :=
  selfAdjoint.expUnitary ((-t) • K)

omit [FiniteDimensional ℂ H] in
theorem coe_propagator (K : Observable H) (t : ℝ) :
    (propagator K t : Op H) = exp ((t : ℂ) • (-Complex.I • (K : Op H))) := by
  have e : Complex.I • (((-t) • K : Observable H) : Op H)
      = (t : ℂ) • (-Complex.I • (K : Op H)) := by
    rw [selfAdjoint.val_smul, ← Complex.coe_smul, smul_smul, smul_smul, Complex.ofReal_neg]
    congr 1
    ring
  rw [propagator, selfAdjoint.expUnitary_coe, e]

omit [FiniteDimensional ℂ H] in
/-- `d/dt exp (-itK) = -iK exp (-itK)`. -/
theorem hasDerivAt_propagator (K : Observable H) (t : ℝ) :
    HasDerivAt (fun s => (propagator K s : Op H))
      (-Complex.I • (K : Op H) * (propagator K t : Op H)) t := by
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℂ) (-Complex.I • (K : Op H)) (t : ℂ))
  simp only [coe_propagator]
  refine ((h.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
    Complex.ofRealCLM.hasDerivAt).congr_deriv ?_
  simp

/-! ### The Schrödinger equation with a bounded Hamiltonian -/

section Schrodinger

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ħ : ℝ} {Ham : Observable H} {ψ : ℝ → H}

/-- **Solutions of the Schrödinger equation exist**: `e^{-itH/ħ} ψ₀`. -/
theorem isSchrodingerEvolution_propagator (hħ : 0 < ħ) (Ham : Observable H) (ψ₀ : H) :
    IsSchrodingerEvolution ħ Ham
      (fun t => (propagator (ħ⁻¹ • Ham) t : H →L[ℂ] H) ψ₀) := by
  have hd : ∀ t, HasDerivAt (fun t => (propagator (ħ⁻¹ • Ham) t : H →L[ℂ] H) ψ₀)
      ((-Complex.I • ((ħ⁻¹ • Ham : Observable H) : H →L[ℂ] H))
        ((propagator (ħ⁻¹ • Ham) t : H →L[ℂ] H) ψ₀)) t := fun t =>
    ((ContinuousLinearMap.apply ℂ H ψ₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_propagator (ħ⁻¹ • Ham) t)
  refine ⟨hħ, fun t => (hd t).differentiableAt, fun t => ?_⟩
  have hħ' : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ.ne'
  rw [(hd t).deriv, _root_.smul_apply, selfAdjoint.val_smul, _root_.smul_apply,
    ← Complex.coe_smul, smul_smul, smul_smul]
  have hc : Complex.I * ħ * -Complex.I * (ħ⁻¹ : ℝ) = 1 := by
    rw [Complex.ofReal_inv]
    field_simp
    rw [Complex.I_sq, neg_neg]
  rw [hc, one_smul]

theorem exists_isSchrodingerEvolution (hħ : 0 < ħ) (Ham : Observable H) (ψ₀ : H) :
    ∃ ψ : ℝ → H, IsSchrodingerEvolution ħ Ham ψ ∧ ψ 0 = ψ₀ := by
  refine ⟨_, isSchrodingerEvolution_propagator hħ Ham ψ₀, ?_⟩
  rw [coe_propagator, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]

/-- **Every solution is `e^{-itH/ħ} ψ(0)`.** -/
theorem eq_propagator (h : IsSchrodingerEvolution ħ Ham ψ) (t : ℝ) :
    ψ t = (propagator (ħ⁻¹ • Ham) t : H →L[ℂ] H) (ψ 0) := by
  have h0 : (propagator (ħ⁻¹ • Ham) 0 : H →L[ℂ] H) = 1 := by
    rw [coe_propagator, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
  refine congrFun (h.eq_of_apply_eq
    (isSchrodingerEvolution_propagator h.hbar_pos Ham (ψ 0)) (t₀ := 0) ?_) t
  rw [h0, one_apply_eq_self]

end Schrodinger

/-- With the generator `-i [K, ·]`, the evolution is `exp (-itK) X exp (itK)`. -/
theorem expMap_hamiltonianGenerator (K : Observable H) (t : ℝ) (X : Op H) :
    expMap (hamiltonianGenerator (K : Op H)) t X
      = (propagator K t : Op H) * X * star (propagator K t : Op H) := by
  set L := hamiltonianGenerator (K : Op H)
  set U := fun s => (propagator K s : Op H) with hU
  set Y := fun s => U s * X * star (U s) with hY
  have hKs : star (K : Op H) = K := K.2.star_eq
  have hYd : ∀ s, HasDerivAt Y (L (Y s)) s := fun s => by
    have h := ((hasDerivAt_propagator K s).mul_const X).mul (hasDerivAt_propagator K s).star
    refine h.congr_deriv ?_
    have e : star (-Complex.I • (K : Op H) * U s) = star (U s) * (Complex.I • (K : Op H)) := by
      rw [star_mul, star_smul, hKs, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
    rw [e, hamiltonianGenerator_apply]
    simp only [hY, hU, neg_smul, neg_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_sub]
    abel
  have hg : ∀ s, HasDerivAt (fun s => expMap L (t - s) (Y s)) 0 s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => (exp (((t - s : ℝ) : ℂ) • toCLM L) : Op H →L[ℂ] Op H))
        (-(toCLM L * exp (((t - s : ℝ) : ℂ) • toCLM L))) s := by
      have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (toCLM L) (t - s)
      have h' := h.scomp s ((hasDerivAt_id s).const_sub t)
      simpa only [Function.comp_def, id_eq, neg_smul, one_smul, ofReal_smul_clm] using h'
    have h2 := ((ContinuousLinearMap.restrictScalarsL ℂ (Op H) (Op H) ℝ ℝ).hasFDerivAt
      |>.comp_hasDerivAt
      s h1).clm_apply (hYd s)
    refine h2.congr_deriv ?_
    have hc : Commute (toCLM L) (exp (((t - s : ℝ) : ℂ) • toCLM L)) := by
      let +nondep : NormedAlgebra ℚ (Op H →L[ℂ] Op H) := .restrictScalars ℚ ℂ _
      refine Commute.exp_right (ContinuousLinearMap.ext fun Z => ?_)
      simp only [mul_apply_eq_comp, smul_apply, map_smul]
    change -((toCLM L * exp (((t - s : ℝ) : ℂ) • toCLM L)) (Y s))
      + (exp (((t - s : ℝ) : ℂ) • toCLM L) : Op H →L[ℂ] Op H) (L (Y s)) = 0
    rw [hc.eq, mul_apply_eq_comp, LinearMap.coe_toContinuousLinearMap', neg_add_cancel]
  have h := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) 0 t
  have hY0 : Y 0 = X := by simp [hY, hU, coe_propagator]
  rwa [sub_zero, sub_self, expMap_zero, hY0] at h

/-- **An evolution without memory is reversible exactly if it is unitary**: every `f t` can be
undone by a physical operation if and only if the generator is `-i [K, ·]`. -/
theorem reversible_iff (hf : IsMemorylessEvolution f) :
    (∀ t, ∃ g : DensityOperator H → DensityOperator H,
        IsPhysicalOperation g ∧ ∀ ρ, g (f t ρ) = ρ)
      ↔ ∃ K : Observable H, IsGenerator f (hamiltonianGenerator (K : Op H)) := by
  constructor
  · intro hrev
    rcases subsingleton_or_nontrivial H with _ | _
    · refine ⟨0, fun t ρ => ContinuousLinearMap.ext fun x => Subsingleton.elim _ _⟩
    obtain ⟨L, hL, -⟩ := hf.existsUnique_generator
    have hU : ∀ t : ℝ, 0 ≤ t → ∃ U : unitary (Op H), expMap L t = sandwich (U : Op H) U := by
      intro t ht
      obtain ⟨g, hg, hgf⟩ := hrev t.toNNReal
      obtain ⟨U, hU⟩ := exists_unitary_of_recovery (hf.physical _) hg hgf
      refine ⟨U, ext_densityOperator fun ρ => ?_⟩
      rw [sandwich_apply, ← hU, hL, Real.coe_toNNReal t ht]
    have hchan : ∀ t : ℝ, 0 ≤ t → IsChannel (expMap L t) := fun t ht => by
      obtain ⟨U, hU⟩ := hU t ht
      have e : sandwich (U : Op H) U = krausMap fun _ : Unit => (U : Op H) :=
        LinearMap.ext fun X => by simp [krausMap_apply_mul]
      rw [hU, e]
      exact isChannel_krausMap _ (by
        simp [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def])
    obtain ⟨K, hK, n, -, V, htr, hLV⟩ := exists_lindbladian_of_isChannel hchan
    -- the Choi operators are multiples of projections, so there are no jumps
    set C := fun t : ℝ => choiOperator (expMap L t) with hC
    set Ω := choiVector H with hΩ
    set N : ℂ := ((‖Ω‖ ^ 2 : ℝ) : ℂ) with hN
    have hN0 : N ≠ 0 := Complex.ofReal_ne_zero.mpr
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr choiVector_ne_zero))
    have hsq : ∀ t : ℝ, 0 ≤ t → C t * C t = N • C t := fun t ht => by
      obtain ⟨U, hU⟩ := hU t ht
      have hw : ⟪choiVectorOf (U : Op H), choiVectorOf (U : Op H)⟫_ℂ = N := by
        have h1 : (TensorProduct.mapL (U : Op H)
            (1 : Op (Anc (Module.finrank ℂ H)))).adjoint ∘L TensorProduct.mapL (U : Op H) 1
            = (1 : Op (H ⊗[ℂ] Anc (Module.finrank ℂ H))) := by
          have h2 : (1 : Op (Anc (Module.finrank ℂ H))).adjoint = 1 :=
            star_one (Op (Anc (Module.finrank ℂ H)))
          have h3 : (U : Op H).adjoint ∘L (U : Op H) = 1 := Unitary.coe_star_mul_self U
          rw [TensorProduct.adjoint_mapL, h2, ← TensorProduct.mapL_comp, h3]
          exact ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y => rfl)
        rw [choiVectorOf, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.comp_apply, h1, one_apply_eq_self, hN]
        refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).trans ?_
        push_cast
        rfl
      simp only [hC, hU, choiOperator_sandwich, ContinuousLinearMap.mul_def, rankOne_comp_rankOne,
        hw]
    have h0 : C 0 = rankOne ℂ Ω Ω := by
      have e : expMap L 0 = sandwich 1 1 := LinearMap.ext fun X => by simp
      simp only [hC, e, choiOperator_sandwich, choiVectorOf_one, hΩ]
    have hd : HasDerivWithinAt C (choiOperator L) (Ici 0) 0 :=
      (hasDerivAt_choiOperator_expMap L).hasDerivWithinAt
    have h1 : choiOperator L * C 0 + C 0 * choiOperator L = N • choiOperator L :=
      (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (hd.mul hd)
        ((hd.fun_const_smul N).congr (fun t ht => hsq t ht) (hsq 0 le_rfl))
    have hP : complementProjection Ω * choiOperator L * complementProjection Ω = 0 := by
      have h2 := congrArg (fun T => complementProjection Ω * T * complementProjection Ω) h1
      have hPC : complementProjection Ω * C 0 = 0 := by
        rw [h0, ContinuousLinearMap.mul_def, comp_rankOne,
          complementProjection_self choiVector_ne_zero, map_zero, zero_apply]
      have hCP : C 0 * complementProjection Ω = 0 := by
        rw [h0, ContinuousLinearMap.mul_def, rankOne_comp,
          (isSelfAdjoint_complementProjection Ω).adjoint_eq,
          complementProjection_self choiVector_ne_zero, map_zero]
      have h3 : complementProjection Ω * (choiOperator L * C 0 + C 0 * choiOperator L)
          * complementProjection Ω = 0 := by
        rw [mul_add, add_mul, ← mul_assoc, mul_assoc _ (C 0), hCP, mul_zero, zero_add,
          ← mul_assoc, hPC, zero_mul, zero_mul]
      rw [h3, mul_smul_comm, smul_mul_assoc] at h2
      exact (smul_eq_zero.mp h2.symm).resolve_left hN0
    have hV : krausMap V = 0 := by
      refine choiOperator_injective ?_
      rw [← compression_choiOperator htr (driftOperator K V), ← lindbladian_eq hK, ← hLV, ← hΩ,
        hP]
      exact (map_zero (choiLinear (H := H))).symm
    have h : lindbladian K V = hamiltonianGenerator K := by
      refine (lindbladian_eq_lindbladian_iff_of_tr_eq_zero hK hK htr fun k => k.elim0).mpr
        ⟨?_, 0, by simp⟩
      rw [hV]
      exact LinearMap.ext fun X => by simp [krausMap_apply_mul]
    exact ⟨⟨K, hK⟩, h ▸ hLV ▸ hL⟩
  · rintro ⟨K, hK⟩ t
    set U := propagator K t
    have hinv : IsChannel (krausMap fun _ : Unit => star (U : Op H)) :=
      isChannel_krausMap _ (by
        simp [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def])
    refine ⟨hinv.apply, hinv.isPhysicalOperation, fun ρ => DensityOperator.ext ?_⟩
    change krausMap (fun _ : Unit => star (U : Op H)) (f t ρ).op = ρ.op
    rw [hK, expMap_hamiltonianGenerator]
    have hU : star (U : Op H) * U = 1 := Unitary.coe_star_mul_self U
    simp only [krausMap_apply_mul, Finset.univ_unique, Finset.sum_singleton, star_star]
    change star (U : Op H) * ((U : Op H) * ρ.op * star (U : Op H)) * U = ρ.op
    simp only [mul_assoc, hU, mul_one]
    rw [← mul_assoc, hU, one_mul]

/-- **The link with the Schrödinger equation**: with the generator `-i [K, ·]`, a pure state stays
pure, `f t |ψ⟩⟨ψ| = |ψ t⟩⟨ψ t|`, where `ψ t` solves the Schrödinger equation with the Hamiltonian
`K` (and `ħ = 1`). The von Neumann equation for it is `vonNeumann_ofState`. -/
theorem IsGenerator.schrodinger {K : Observable H}
    (h : IsGenerator f (hamiltonianGenerator (K : Op H))) (ψ : State H) :
    ∃ φ : ℝ → H, IsSchrodingerEvolution 1 K φ ∧ φ 0 = ψ.vec ∧
      ∀ t : ℝ≥0, (f t (ofState ψ)).op = rankOne ℂ (φ t) (φ t) := by
  set φ := fun t => (propagator K t : Op H) ψ.vec with hφ
  have hφS : IsSchrodingerEvolution 1 K φ := by
    have h1 := isSchrodingerEvolution_propagator one_pos K ψ.vec
    have e : (1 : ℝ)⁻¹ • K = K := Subtype.ext (by rw [selfAdjoint.val_smul, inv_one, one_smul])
    rwa [e] at h1
  refine ⟨φ, hφS, ?_, fun t => ?_⟩
  · simp [hφ, coe_propagator]
  · rw [h, expMap_hamiltonianGenerator]
    change (propagator K t : Op H) * rankOne ℂ ψ.vec ψ.vec * star (propagator K t : Op H) = _
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, comp_rankOne, rankOne_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]

end PhysicsMath.QuantumMechanics.OpenSystems
