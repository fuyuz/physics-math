module

public import Mathlib.Analysis.CStarAlgebra.Exponential
public import PhysicsMath.Mathematics.ExpExpansion
public import PhysicsMath.QuantumMechanics.Channels.Dilation
public import PhysicsMath.QuantumMechanics.OpenSystems.LindbladForm

/-!
# The Lindblad equation from the Schrödinger equation: repeated collisions

In every time step `τ` the system interacts with a fresh environment `E` in the fixed pure state
`e`, by the Hamiltonian `H₀ + V / √τ`, and the environment is then discarded. For `τ → 0` the
state after the time `t` converges to the solution of the Lindblad equation with the Hamiltonian
`K = ⟨e|H₀|e⟩` and the jump operators `L k = ⟨b k|V|e⟩`, `b` a basis of the environment.

## Physical assumptions
These are properties of the model, not postulates.
- The environment is new in every step: it keeps no memory.
- The coupling grows as `1 / √τ`. With a coupling of fixed size the limit is the unitary evolution
  with `K`.
- `⟨e|V|e⟩ = 0`: the coupling has no mean value in the state of the environment. Otherwise there
  is a term of the order `1 / √τ` in `K`, and no limit.

## Main results
- `tendsto_collisionMap_pow`: **the limit of repeated collisions**
- `tendsto_collisionMap_iterate`: the same for density operators
- `exists_collisions_tendsto`: **every Lindblad generator arises in this way**

## References
- H.-P. Breuer, F. Petruccione, *The Theory of Open Quantum Systems* (2002), Ch. 3
- S. Attal, Y. Pautrat, *From repeated to continuous quantum interactions*, Ann. Henri Poincaré 7,
  59 (2006)
-/

@[expose] public section

open NormedSpace Filter InnerProductSpace
open scoped Topology NNReal InnerProductSpace TensorProduct

namespace PhysicsMath.QuantumMechanics.OpenSystems

open Foundations Composite MixedStates MixedStates.DensityOperator Channels Mathematics

section Unitary

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [CompleteSpace F]

/-- The evolution operator `exp (-iτ (H₀ + V / √τ))` of one collision. -/
noncomputable def collisionUnitary (H₀ V : Observable F) (τ : ℝ) : unitary (Op F) :=
  selfAdjoint.expUnitary (-(Real.sqrt τ • V + τ • H₀))

omit [FiniteDimensional ℂ F] in
/-- In the variable `s = √τ` the collision is `exp (s (-iV) + s² (-iH₀))`. -/
private theorem coe_collisionUnitary_sq (H₀ V : Observable F) {s : ℝ} (hs : 0 ≤ s) :
    (collisionUnitary H₀ V (s ^ 2) : Op F)
      = exp ((s : ℂ) • ((-Complex.I) • (V : Op F))
        + (s : ℂ) ^ 2 • ((-Complex.I) • (H₀ : Op F))) := by
  rw [collisionUnitary, selfAdjoint.expUnitary_coe, Real.sqrt_sq hs]
  congr 1
  simp only [AddSubgroup.coe_neg, AddSubgroup.coe_add, selfAdjoint.val_smul,
    ← Complex.ofReal_pow, Complex.coe_smul]
  simp only [smul_neg, smul_add, neg_smul, smul_comm Complex.I]
  abel

end Unitary

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]
variable (H₀ V : Observable (H ⊗[ℂ] E)) (e : State E)

/-- One step: a collision of duration `τ` with a new environment, which is then ignored. -/
noncomputable def collisionMap (τ : ℝ) : SuperOp H H :=
  dilationMap (collisionUnitary H₀ V τ : Op (H ⊗[ℂ] E)) e.vec

/-- The Hamiltonian `⟨e|H₀|e⟩` of the limit. -/
noncomputable def collisionHamiltonian : Op H :=
  (tmulRight e.vec).adjoint ∘L (H₀ : Op (H ⊗[ℂ] E)) ∘L tmulRight e.vec

/-- The jump operators `⟨b k|V|e⟩` of the limit. -/
noncomputable def collisionJumps {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) (k : ι) :
    Op H :=
  (tmulRight (b k)).adjoint ∘L (V : Op (H ⊗[ℂ] E)) ∘L tmulRight e.vec

omit [CompleteSpace E] in
theorem isSelfAdjoint_collisionHamiltonian : IsSelfAdjoint (collisionHamiltonian H₀ e) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_
  rw [collisionHamiltonian, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.isSelfAdjoint_iff'.mp H₀.2,
    ContinuousLinearMap.comp_assoc]

omit [CompleteSpace E] in
/-- Each step is a channel. -/
theorem isChannel_collisionMap (τ : ℝ) : IsChannel (collisionMap H₀ V e τ) :=
  isChannel_dilationMap _ _

omit [CompleteSpace E] in
private theorem collisionMap_apply {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) (τ : ℝ)
    (X : Op H) :
    collisionMap H₀ V e τ X = ∑ k, (tmulRight (b k)).adjoint ∘L
      ((collisionUnitary H₀ V τ : Op (H ⊗[ℂ] E)) ∘L (tmulRight e.vec ∘L X ∘L
        (tmulRight e.vec).adjoint) ∘L star (collisionUnitary H₀ V τ : Op (H ⊗[ℂ] E))) ∘L
      tmulRight (b k) := by
  rw [collisionMap, dilationMap_apply, ← tmulRight_comp_adjoint, partialTrace_eq b,
    krausMap_apply]
  simp only [ContinuousLinearMap.adjoint_adjoint]
  rfl

/-! ### The three terms of the expansion -/

omit [CompleteSpace E] in
/-- `Tr_E (A X ⟨e|) = ⟨e|A X`: the environment is left in the state `e` on one side. -/
private theorem sum_adjoint_comp_left {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E)
    (A : H →L[ℂ] H ⊗[ℂ] E) :
    ∑ k, (tmulRight (b k)).adjoint ∘L (A ∘L (tmulRight e.vec).adjoint) ∘L tmulRight (b k)
      = (tmulRight e.vec).adjoint ∘L A := by
  have h : ∀ k, (tmulRight (H₁ := H) e.vec).adjoint ∘L tmulRight (b k)
      = ⟪e.vec, b k⟫_ℂ • (1 : Op H) := fun k => adjoint_tmulRight_comp_tmulRight _ _
  have he : (tmulRight (H₁ := H) e.vec) = ∑ k, ⟪b k, e.vec⟫_ℂ • tmulRight (b k) := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [_root_.sum_apply, _root_.smul_apply]
    change x ⊗ₜ[ℂ] e.vec = ∑ k, ⟪b k, e.vec⟫_ℂ • (x ⊗ₜ[ℂ] b k)
    conv_lhs => rw [← b.sum_repr' e.vec]
    simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul]
  conv_rhs => rw [he, map_sum, ContinuousLinearMap.finsetSum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smulₛₗ, inner_conj_symm, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_assoc, h]
  simp only [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.comp_smul]

omit [CompleteSpace E] in
/-- `Tr_E (|e⟩ X A) = X A|e⟩`. -/
private theorem sum_adjoint_comp_right {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E)
    (A : H ⊗[ℂ] E →L[ℂ] H) :
    ∑ k, (tmulRight (b k)).adjoint ∘L (tmulRight e.vec ∘L A) ∘L tmulRight (b k)
      = A ∘L tmulRight e.vec := by
  have h := congrArg ContinuousLinearMap.adjoint (sum_adjoint_comp_left e b A.adjoint)
  simpa only [map_sum, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc] using h

/-! ### The orders in `√τ` -/

omit [CompleteSpace E] in
private theorem partialTrace_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E)
    (A : Op (H ⊗[ℂ] E)) :
    partialTrace E A = ∑ k, (tmulRight (b k)).adjoint ∘L A ∘L tmulRight (b k) := by
  rw [partialTrace_eq b, krausMap_apply]
  simp only [ContinuousLinearMap.adjoint_adjoint]

omit [CompleteSpace E] in
/-- The second order in `√τ` gives the generator. -/
private theorem partialTrace_second_order {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E)
    (X : Op H) :
    let W1 : Op (H ⊗[ℂ] E) := (-Complex.I) • (V : Op (H ⊗[ℂ] E))
    let W2 := (-Complex.I) • (H₀ : Op (H ⊗[ℂ] E)) + (2 : ℂ)⁻¹ • W1 ^ 2
    let Z : Op (H ⊗[ℂ] E) := tmulRight e.vec ∘L X ∘L (tmulRight e.vec).adjoint
    partialTrace E (W2 * Z + Z * star W2 + W1 * Z * star W1)
      = lindbladian (collisionHamiltonian H₀ e) (collisionJumps V e b) X := by
  intro W1 W2 Z
  set t : H →L[ℂ] H ⊗[ℂ] E := tmulRight e.vec with ht
  have hPapply := partialTrace_eq_sum (H := H) b
  have hstarV : star W1 = Complex.I • (V : Op (H ⊗[ℂ] E)) := by
    rw [show W1 = (-Complex.I) • (V : Op (H ⊗[ℂ] E)) from rfl, star_smul, V.2.star_eq, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg]
  have hstarY : star ((-Complex.I) • (H₀ : Op (H ⊗[ℂ] E)))
      = Complex.I • (H₀ : Op (H ⊗[ℂ] E)) := by
    rw [star_smul, H₀.2.star_eq, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
  set v : Op (H ⊗[ℂ] E) := (V : Op (H ⊗[ℂ] E)) with hv
  set N : Op H := t.adjoint ∘L (v * v) ∘L t with hN
  have hsumN : ∑ k, star (collisionJumps V e b k) * collisionJumps V e b k = N := by
    have h : ∀ k, star (collisionJumps V e b k) * collisionJumps V e b k
        = t.adjoint ∘L v ∘L (tmulRight (b k) ∘L (tmulRight (b k)).adjoint) ∘L v ∘L t :=
      fun k => by
        rw [ContinuousLinearMap.star_eq_adjoint, collisionJumps,
          ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.adjoint_adjoint,
          ContinuousLinearMap.isSelfAdjoint_iff'.mp V.2]
        rfl
    simp only [h, ← ContinuousLinearMap.comp_finsetSum, ← ContinuousLinearMap.finsetSum_comp,
      sum_tmulRight_comp_adjoint]
    rfl
  have hjump : partialTrace E (v * Z * v)
      = ∑ k, collisionJumps V e b k * X * star (collisionJumps V e b k) := by
    rw [hPapply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, collisionJumps, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp V.2]
    rfl
  have hleft : ∀ A : Op (H ⊗[ℂ] E), partialTrace E (A * Z) = (t.adjoint ∘L A ∘L t) * X := fun A =>
    by
    have h : A * Z = (A ∘L t ∘L X) ∘L t.adjoint := rfl
    rw [h, hPapply, sum_adjoint_comp_left]
    rfl
  have hright : ∀ A : Op (H ⊗[ℂ] E), partialTrace E (Z * A) = X * (t.adjoint ∘L A ∘L t) := fun A =>
    by
    have h : Z * A = t ∘L (X ∘L t.adjoint ∘L A) := rfl
    rw [h, hPapply, sum_adjoint_comp_right]
    rfl
  have hW2' : W2 = (-Complex.I) • (H₀ : Op (H ⊗[ℂ] E)) - (2 : ℂ)⁻¹ • (v * v) := by
    rw [show W2 = (-Complex.I) • (H₀ : Op (H ⊗[ℂ] E)) + (2 : ℂ)⁻¹ • W1 ^ 2 from rfl,
      show W1 = (-Complex.I) • v from rfl, pow_two, smul_mul_smul_comm, neg_mul_neg,
        Complex.I_mul_I,
      neg_one_smul, smul_neg, ← sub_eq_add_neg]
  have hstarW2 : star W2 = Complex.I • (H₀ : Op (H ⊗[ℂ] E)) - (2 : ℂ)⁻¹ • (v * v) := by
    have hvs : star v = v := V.2.star_eq
    rw [hW2', star_sub, hstarY, star_smul, star_mul, hvs, star_inv₀, star_ofNat]
  have hW1Z : W1 * Z * star W1 = v * Z * v := by
    rw [hstarV, show W1 = (-Complex.I) • v from rfl, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      smul_smul, neg_mul,
      Complex.I_mul_I, neg_neg, one_smul]
  rw [hW1Z, hstarW2, hW2', map_add, map_add, hjump, sub_mul, mul_sub, map_sub, map_sub,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, map_smul, map_smul, map_smul,
    map_smul, hleft, hright, hleft, hright, ← hN, lindbladian_apply, Finset.sum_sub_distrib,
    ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsumN,
    show t.adjoint ∘L (H₀ : Op (H ⊗[ℂ] E)) ∘L t = collisionHamiltonian H₀ e from rfl]
  module

variable (hV : (tmulRight e.vec).adjoint ∘L (V : Op (H ⊗[ℂ] E)) ∘L tmulRight e.vec
  = (0 : Op H))
include hV

omit [CompleteSpace E] in
/-- The first order in `√τ` vanishes, because the coupling has no mean value. -/
private theorem partialTrace_first_order (X : Op H) :
    let W1 : Op (H ⊗[ℂ] E) := (-Complex.I) • (V : Op (H ⊗[ℂ] E))
    let Z : Op (H ⊗[ℂ] E) := tmulRight e.vec ∘L X ∘L (tmulRight e.vec).adjoint
    partialTrace E (W1 * Z + Z * star W1) = 0 := by
  intro W1 Z
  set t : H →L[ℂ] H ⊗[ℂ] E := tmulRight e.vec with ht
  have hPapply := partialTrace_eq_sum (H := H) (stdOrthonormalBasis ℂ E)
  have hstarV : star W1 = Complex.I • (V : Op (H ⊗[ℂ] E)) := by
    rw [show W1 = (-Complex.I) • (V : Op (H ⊗[ℂ] E)) from rfl, star_smul, V.2.star_eq, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg]
  have hl : partialTrace E ((V : Op (H ⊗[ℂ] E)) * Z) = 0 := by
    have h : (V : Op (H ⊗[ℂ] E)) * Z = ((V : Op (H ⊗[ℂ] E)) ∘L t ∘L X) ∘L t.adjoint := rfl
    have h0 : t.adjoint ∘L ((V : Op (H ⊗[ℂ] E)) ∘L t ∘L X)
        = (t.adjoint ∘L (V : Op (H ⊗[ℂ] E)) ∘L t) ∘L X := by
      simp only [ContinuousLinearMap.comp_assoc]
    rw [h, hPapply, sum_adjoint_comp_left, h0, hV, ContinuousLinearMap.zero_comp]
  have hr : partialTrace E (Z * (V : Op (H ⊗[ℂ] E))) = 0 := by
    have h : Z * (V : Op (H ⊗[ℂ] E)) = t ∘L (X ∘L t.adjoint ∘L (V : Op (H ⊗[ℂ] E))) := rfl
    rw [h, hPapply, sum_adjoint_comp_right, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc, hV, ContinuousLinearMap.comp_zero]
  rw [hstarV, show W1 = (-Complex.I) • (V : Op (H ⊗[ℂ] E)) from rfl, smul_mul_assoc, mul_smul_comm,
    map_add, map_smul, map_smul, hl, hr,
    smul_zero, smul_zero, add_zero]

/-! ### The limit -/

omit [CompleteSpace E] in
private theorem tendsto_collisionMap_sub {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E)
    (X : Op H) :
    Tendsto (fun s : ℝ => ((s : ℂ) ^ 2)⁻¹ • (collisionMap H₀ V e (s ^ 2) X - X)) (𝓝[>] 0)
      (𝓝 (lindbladian (collisionHamiltonian H₀ e) (collisionJumps V e b) X)) := by
  set t : H →L[ℂ] H ⊗[ℂ] E := tmulRight e.vec with ht
  set W1 : Op (H ⊗[ℂ] E) := (-Complex.I) • (V : Op (H ⊗[ℂ] E)) with hW1
  set Y : Op (H ⊗[ℂ] E) := (-Complex.I) • (H₀ : Op (H ⊗[ℂ] E)) with hY
  set Z : Op (H ⊗[ℂ] E) := t ∘L X ∘L t.adjoint with hZ
  set W : ℝ → Op (H ⊗[ℂ] E) := fun s => exp ((s : ℂ) • W1 + (s : ℂ) ^ 2 • Y) with hW
  set Q : ℝ → Op (H ⊗[ℂ] E) := fun s => ((s : ℂ) ^ 2)⁻¹ • (W s - 1 - (s : ℂ) • W1) with hQ
  set W2 := Y + (2 : ℂ)⁻¹ • W1 ^ 2 with hW2
  set P : Op (H ⊗[ℂ] E) →L[ℂ] Op H := LinearMap.toContinuousLinearMap (partialTrace E) with hP
  have hPapply : ∀ A, P A = ∑ k, (tmulRight (b k)).adjoint ∘L A ∘L tmulRight (b k) :=
    partialTrace_eq_sum b
  have htt : t.adjoint ∘L t = (1 : Op H) := by
    rw [ht, adjoint_tmulRight_comp_tmulRight, inner_self_eq_norm_sq_to_K, e.norm_vec]
    simp
  have hPZ : P Z = X := by
    rw [hPapply, hZ, ← ContinuousLinearMap.comp_assoc, sum_adjoint_comp_left,
      ← ContinuousLinearMap.comp_assoc, htt]
    rfl
  have h1 : P (W1 * Z + Z * star W1) = 0 := partialTrace_first_order V e hV X
  have h2 : P (W2 * Z + Z * star W2 + W1 * Z * star W1)
      = lindbladian (collisionHamiltonian H₀ e) (collisionJumps V e b) X :=
    partialTrace_second_order H₀ V e b X
  -- the limit
  have hQlim : Tendsto Q (𝓝[>] 0) (𝓝 W2) :=
    (tendsto_exp_second_order W1 Y).mono_left (nhdsWithin_mono _ fun s hs => ne_of_gt hs)
  have hs0 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun s : ℝ => P (Q s * Z + Z * star (Q s) + W1 * Z * star W1
      + (s : ℂ) • (W1 * Z * star (Q s) + Q s * Z * star W1)
      + (s : ℂ) ^ 2 • (Q s * Z * star (Q s)))) (𝓝[>] 0)
      (𝓝 (P (W2 * Z + Z * star W2 + W1 * Z * star W1))) := by
    refine (P.continuous.tendsto _).comp ?_
    have h := ((((hQlim.mul_const Z).add (hQlim.star.const_mul Z)).add_const
      (W1 * Z * star W1)).add (hs0.smul ((hQlim.star.const_mul (W1 * Z)).add
      ((hQlim.mul_const Z).mul_const (star W1))))).add
      ((hs0.pow 2).smul ((hQlim.mul_const Z).mul hQlim.star))
    simpa using h
  rw [h2] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) => ?_)
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hU : (collisionUnitary H₀ V (s ^ 2) : Op (H ⊗[ℂ] E)) = W s :=
    coe_collisionUnitary_sq H₀ V hs.le
  have hWQ : W s = 1 + (s : ℂ) • W1 + (s : ℂ) ^ 2 • Q s := by
    rw [hQ]
    simp only [smul_inv_smul₀ (pow_ne_zero 2 hs')]
    abel
  have hPU : collisionMap H₀ V e (s ^ 2) X = P (W s * Z * star (W s)) := by
    rw [collisionMap_apply H₀ V e b, hPapply, hU]
    rfl
  have hstarW : star (W s) = 1 + (s : ℂ) • star W1 + (s : ℂ) ^ 2 • star (Q s) := by
    simp only [hWQ, star_add, star_one, star_smul, star_pow, Complex.star_def,
      Complex.conj_ofReal]
  have hprod : W s * Z * star (W s) = Z + (s : ℂ) • (W1 * Z + Z * star W1)
      + (s : ℂ) ^ 2 • (Q s * Z + Z * star (Q s) + W1 * Z * star W1
        + (s : ℂ) • (W1 * Z * star (Q s) + Q s * Z * star W1)
        + (s : ℂ) ^ 2 • (Q s * Z * star (Q s))) := by
    rw [hstarW, hWQ]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_smul]
    module
  dsimp only
  have hPlin : ∀ A B C : Op (H ⊗[ℂ] E), P (A + (s : ℂ) • B + (s : ℂ) ^ 2 • C)
      = P A + (s : ℂ) • P B + (s : ℂ) ^ 2 • P C := fun A B C => by
    simp only [map_add, map_smul]
  conv_rhs => rw [hPU, hprod, hPlin, hPZ, h1, smul_zero, add_zero, add_sub_cancel_left,
    inv_smul_smul₀ (pow_ne_zero 2 hs')]

omit [CompleteSpace E] in
/-- **The limit of repeated collisions**: for `τ → 0`, the `⌊t/τ⌋` collisions up to the time `t`
act as `exp (t 𝓛)`. -/
theorem tendsto_collisionMap_pow {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) {t : ℝ}
    (ht : 0 ≤ t) (X : Op H) :
    Tendsto (fun τ => (collisionMap H₀ V e τ ^ ⌊t / τ⌋₊) X) (𝓝[>] 0)
      (𝓝 (expMap (lindbladian (collisionHamiltonian H₀ e) (collisionJumps V e b)) t X)) := by
  set L := lindbladian (collisionHamiltonian H₀ e) (collisionJumps V e b) with hL
  set F : ℝ → Op H →L[ℂ] Op H := fun τ => toCLM (collisionMap H₀ V e τ) with hF
  have hsqrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun τ hτ =>
      Real.sqrt_pos.mpr hτ⟩
    have h := Real.continuous_sqrt.tendsto 0
    rw [Real.sqrt_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hder : Tendsto (fun τ : ℝ => τ⁻¹ • (F τ - 1)) (𝓝[>] 0) (𝓝 (toCLM L)) := by
    refine tendsto_clm_of_apply fun Y => ?_
    refine ((tendsto_collisionMap_sub H₀ V e hV b Y).comp hsqrt).congr'
      (eventually_nhdsWithin_of_forall fun τ (hτ : 0 < τ) => ?_)
    rw [Function.comp_apply, ← Complex.ofReal_pow, Real.sq_sqrt hτ.le, ← Complex.ofReal_inv,
      Complex.coe_smul]
    rfl
  have hn : Tendsto (fun τ : ℝ => (⌊t / τ⌋₊ : ℝ) * τ) (𝓝[>] 0) (𝓝 t) := by
    have h := (tendsto_nat_floor_mul_div_atTop ht).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
    refine h.congr fun τ => ?_
    rw [Function.comp_apply, div_inv_eq_mul, div_eq_mul_inv]
  have h := tendsto_pow_exp (F := F) (h := fun τ => τ) tendsto_id hn hder
  have h' := ((ContinuousLinearMap.apply ℂ (Op H) X).continuous.tendsto _).comp h
  rw [expMap_apply, ofReal_smul_clm]
  refine h'.congr fun τ => ?_
  have hpow : ∀ n, (F τ ^ n) X = (collisionMap H₀ V e τ ^ n) X := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, ih]
      rfl
  exact hpow _

omit [CompleteSpace E] in
/-- **The same for states**: repeated collisions converge to the evolution without memory with the
Hamiltonian `⟨e|H₀|e⟩` and the jump operators `⟨b k|V|e⟩`. -/
theorem tendsto_collisionMap_iterate {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E)
    (t : ℝ≥0) (ρ : DensityOperator H) :
    Tendsto (fun τ => (((isChannel_collisionMap H₀ V e τ).apply)^[⌊(t : ℝ) / τ⌋₊] ρ).op)
      (𝓝[>] 0)
      (𝓝 (lindbladEvolution _ (isSelfAdjoint_collisionHamiltonian H₀ e)
        (collisionJumps V e b) t ρ).op) := by
  rw [isGenerator_lindbladEvolution]
  refine (tendsto_collisionMap_pow H₀ V e hV b t.coe_nonneg ρ.op).congr fun τ => ?_
  generalize ⌊(t : ℝ) / τ⌋₊ = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Function.iterate_succ_apply', mul_apply_eq_comp, ih]
    rfl

omit [CompleteSpace E] hV in
/-- **Every Lindblad generator arises from repeated collisions**: for every Hamiltonian `K` and
jump operators `L` there is a model of collisions with an environment of `n + 1` levels whose limit
is the evolution with `K` and `L`. -/
theorem exists_collisions_tendsto {n : ℕ} {K : Op H} (hK : IsSelfAdjoint K) (L : Fin n → Op H) :
    ∃ (H₀ V : Observable (H ⊗[ℂ] Anc (n + 1))) (e : State (Anc (n + 1))),
      ∀ (t : ℝ≥0) (ρ : DensityOperator H),
        Tendsto (fun τ => (((isChannel_collisionMap H₀ V e τ).apply)^[⌊(t : ℝ) / τ⌋₊] ρ).op)
          (𝓝[>] 0) (𝓝 (lindbladEvolution K hK L t ρ).op) := by
  set b := EuclideanSpace.basisFun (Fin (n + 1)) ℂ with hb
  set T : Fin (n + 1) → H →L[ℂ] H ⊗[ℂ] Anc (n + 1) := fun k => tmulRight (b k) with hT
  have hTT : ∀ i j, (T i).adjoint ∘L T j = if i = j then (1 : Op H) else 0 := fun i j => by
    rw [hT, adjoint_tmulRight_comp_tmulRight, b.inner_eq_ite, ite_smul, one_smul, zero_smul]
  set A : Op (H ⊗[ℂ] Anc (n + 1)) := ∑ k : Fin n, T k.succ ∘L L k ∘L (T 0).adjoint with hA
  have hH₀ : IsSelfAdjoint (T 0 ∘L K ∘L (T 0).adjoint) := by
    refine ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.isSelfAdjoint_iff'.mp hK,
      ContinuousLinearMap.comp_assoc]
  set H₀ : Observable (H ⊗[ℂ] Anc (n + 1)) := ⟨_, hH₀⟩ with hH₀def
  set V : Observable (H ⊗[ℂ] Anc (n + 1)) := ⟨A + star A, IsSelfAdjoint.add_star_self A⟩ with hVdef
  set e : State (Anc (n + 1)) := ⟨b 0, b.norm_eq_one 0⟩ with he
  -- the matrix elements of the coupling
  have hrow : ∀ j, (T j).adjoint ∘L (V : Op (H ⊗[ℂ] Anc (n + 1))) ∘L T 0
      = ∑ k : Fin n, if j = k.succ then L k else 0 := fun j => by
    have h1 : (T j).adjoint ∘L A ∘L T 0 = ∑ k : Fin n, if j = k.succ then L k else 0 := by
      rw [hA, ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h : (T j).adjoint ∘L (T k.succ ∘L L k ∘L (T 0).adjoint) ∘L T 0
          = ((T j).adjoint ∘L T k.succ) ∘L L k ∘L ((T 0).adjoint ∘L T 0) := by
        simp only [ContinuousLinearMap.comp_assoc]
      rw [h, hTT, hTT, ite_eq_left rfl]
      split_ifs <;> simp [ContinuousLinearMap.one_def]
    have h2 : (T j).adjoint ∘L star A ∘L T 0 = 0 := by
      rw [hA, star_sum, ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum]
      refine Finset.sum_eq_zero fun k _ => ?_
      have h : star (T k.succ ∘L L k ∘L (T 0).adjoint)
          = T 0 ∘L star (L k) ∘L (T k.succ).adjoint := by
        simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]
      have h' : (T j).adjoint ∘L (T 0 ∘L star (L k) ∘L (T k.succ).adjoint) ∘L T 0
          = (T j).adjoint ∘L T 0 ∘L star (L k) ∘L ((T k.succ).adjoint ∘L T 0) := by
        simp only [ContinuousLinearMap.comp_assoc]
      rw [h, h', hTT k.succ, ite_eq_right (Fin.succ_ne_zero k)]
      simp only [ContinuousLinearMap.comp_zero]
    change (T j).adjoint ∘L (A + star A) ∘L T 0 = _
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, h1, h2, add_zero]
  have hV : (tmulRight e.vec).adjoint ∘L (V : Op (H ⊗[ℂ] Anc (n + 1))) ∘L tmulRight e.vec
      = (0 : Op H) :=
    (hrow 0).trans (Finset.sum_eq_zero fun k _ => ite_eq_right (Fin.succ_ne_zero k).symm)
  have hK' : collisionHamiltonian H₀ e = K := by
    have h : collisionHamiltonian H₀ e
        = ((T 0).adjoint ∘L T 0) ∘L K ∘L ((T 0).adjoint ∘L T 0) := by
      change (T 0).adjoint ∘L (T 0 ∘L K ∘L (T 0).adjoint) ∘L T 0 = _
      simp only [ContinuousLinearMap.comp_assoc]
    rw [h, hTT, ite_eq_left rfl, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_id]
  have h0 : collisionJumps V e b 0 = 0 :=
    (hrow 0).trans (Finset.sum_eq_zero fun k _ => ite_eq_right (Fin.succ_ne_zero k).symm)
  have hsucc : ∀ k : Fin n, collisionJumps V e b k.succ = L k := fun k =>
    (hrow k.succ).trans (by simp [Fin.succ_inj])
  have hgen : lindbladian K (collisionJumps V e b) = lindbladian K L :=
    LinearMap.ext fun X => by
      simp only [lindbladian_apply, Fin.sum_univ_succ (n := n), h0, hsucc, star_zero, zero_mul,
        mul_zero, add_zero, smul_zero, sub_zero, zero_add]
  refine ⟨H₀, V, e, fun t ρ => ?_⟩
  have h := tendsto_collisionMap_iterate H₀ V e hV b t ρ
  rwa [isGenerator_lindbladEvolution, hK', hgen, ← isGenerator_lindbladEvolution hK] at h

end PhysicsMath.QuantumMechanics.OpenSystems
