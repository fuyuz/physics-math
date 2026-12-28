module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.CondensedMatter.BoseCondensate.MeanField.Conservation
public import PhysicsMath.Mathematics.CommutingProjections

/-!
# The condensate stays a condensate and follows the nonlinear equation

`N` bosons evolve with the Schrödinger equation of `H_N`, and a function `φ` with the equation of
Hartree. The **depletion** `α = ‖q₁ ψ‖²`, `q = 1 - |φ⟩⟨φ|`, is the fraction of the particles that
are not in the state `φ`. It obeys `|α'| ≤ (M/ħ) (6 α + 1/(N-1))` with `M = max |w|`, hence
`α t ≤ e^{6Mt/ħ} α 0 + (e^{6Mt/ħ} - 1)/(6(N-1))`. If all particles start in the state `φ 0`, then
`α t = O(1/N)` at every fixed time. This is the method of Pickl.

## Physical assumptions
- Those of `Basic.lean`: the Schrödinger equation for `ψ`, which is a symmetric vector (bosons).
- The equation of Hartree for `φ` is the equation to be derived: it is not a law of nature here.

## Main definitions
- `depletion φ ψ`: the fraction of particles outside the state `φ`

## Main results
- `hasDerivAt_norm_sq_orthogonal`: the derivative of `‖q_j ψ‖²`
- `abs_interaction_term_le`: the estimate of Pickl
- `depletion_le`: **the main theorem**
- `depletion_le_of_productState`: `α t ≤ (e^{6Mt/ħ} - 1)/(6(N-1))` for a product state at the
  beginning
- `tendsto_depletion`: `α t → 0` as `N → ∞`

## Not covered
- The constant `6M` grows without bound for a contact interaction in the continuum; the limit with
  the scattering length (Erdős, Schlein and Yau) needs other methods.
- Times that grow with `N`.
- Positive temperature.

## References
- P. Pickl, *A simple derivation of mean field limits for quantum systems*, Lett. Math. Phys.
  **97**, 151 (2011)
- A. Knowles, P. Pickl, *Mean-field dynamics: singular potentials and rate of convergence*, Commun.
  Math. Phys. **298**, 101 (2010)
- K. Hepp, *The classical limit for quantum mechanical correlation functions*, Commun. Math. Phys.
  **35**, 265 (1974)
- L. Erdős, B. Schlein, H.-T. Yau, *Derivation of the Gross–Pitaevskii equation for the dynamics of
  Bose–Einstein condensate*, Ann. Math. **172**, 291 (2010) (not covered)
-/

@[expose] public section

open scoped InnerProductSpace Matrix ComplexConjugate Topology
open Matrix PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.Foundations Filter

namespace PhysicsMath.CondensedMatter.BoseCondensate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
variable {ħ M : ℝ} {h : Matrix ι ι ℂ} {w : ι → ι → ℝ} {φ : ℝ → EuclideanSpace ℂ ι}

/-- The **depletion** of the condensate: the fraction of the particles that are not in the state
`φ`, `(1/N) ∑_j ‖q_j ψ‖²` with `q = 1 - |φ⟩⟨φ|`. -/
noncomputable def depletion (f : EuclideanSpace ℂ ι) (ψ : PowerSpace ι N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j, ‖atFactor j (1 - rankOneMatrix f) ψ‖ ^ 2

theorem depletion_nonneg (f : EuclideanSpace ℂ ι) (ψ : PowerSpace ι N) : 0 ≤ depletion f ψ :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- In a symmetric state the depletion is `‖q_j ψ‖²` for any particle `j`. -/
theorem depletion_eq_of_isSymmetricVector {ψ : PowerSpace ι N} (hψ : IsSymmetricVector ψ)
    (f : EuclideanSpace ℂ ι) (j : Fin N) :
    depletion f ψ = ‖atFactor j (1 - rankOneMatrix f) ψ‖ ^ 2 := by
  have : (N : ℝ) ≠ 0 := by
    have := Fin.pos j
    positivity
  simp only [depletion, hψ.norm_atFactor_eq _ _ j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ this]

/-- The product state has no depletion. -/
theorem depletion_productState {f : EuclideanSpace ℂ ι} (hf : ‖f‖ = 1) :
    depletion f (productState N f) = 0 := by
  have h : ∀ j : Fin N, atFactor j (1 - rankOneMatrix f) (productState N f) = 0 := by
    intro j
    have h1 : toEuclideanCLM (𝕜 := ℂ) (1 - rankOneMatrix f) f = 0 := by
      rw [map_sub, map_one, _root_.sub_apply, one_apply_eq_self, toEuclideanCLM_rankOneMatrix,
        inner_self_eq_norm_sq_to_K, hf]
      simp
    rw [productState, atFactor_productVector, h1]
    refine PiLp.ext fun x => ?_
    rw [productVector_apply, PiLp.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  simp only [depletion, h, norm_zero]
  simp

/-! ### The derivative -/

/-- `‖q_j ψ‖²` for a projection `q_j` is `⟨ψ, q_j ψ⟩`. -/
theorem norm_sq_atFactor_of_isStarProjection {Q : Matrix ι ι ℂ} (hQ : IsStarProjection Q)
    (j : Fin N) (ψ : PowerSpace ι N) :
    ((‖atFactor j Q ψ‖ ^ 2 : ℝ) : ℂ) = ⟪ψ, atFactor j Q ψ⟫_ℂ := by
  have hQ' := hQ.map (atFactor j)
  have hs := hQ'.isSelfAdjoint.isSymmetric ψ (atFactor j Q ψ)
  have hi := DFunLike.congr_fun hQ'.isIdempotentElem.eq ψ
  rw [ContinuousLinearMap.coe_coe, ← mul_apply_eq_comp, hi] at hs
  rw [← hs, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The interaction of the particle `j` with the others, minus the potential of the condensate:
`(1/(N-1)) ∑_{k ≠ j} (w(x_j, x_k) - V(x_j))`. -/
noncomputable def fluctuation (w : ι → ι → ℝ) (f : EuclideanSpace ℂ ι) (j : Fin N)
    (x : Fin N → ι) : ℝ :=
  ((N : ℝ) - 1)⁻¹ * ∑ k ∈ Finset.univ.erase j, (w (x j) (x k) - meanPotential w f (x j))

/-- The derivative of the matrix `1 - |φ⟩⟨φ|` along the equation of Hartree is
`-(i/ħ) [h + V, 1 - |φ⟩⟨φ|]`. -/
theorem SolvesHartree.hasDerivAt_orthogonal (hφ : SolvesHartree ħ h w φ) (hh : h.IsHermitian)
    (j : Fin N) (t : ℝ) :
    HasDerivAt (fun s => atFactor j (1 - rankOneMatrix (φ s)))
      ((-(Complex.I / ħ)) • (atFactor j (hartreeMatrix h w (φ t))
          * atFactor j (1 - rankOneMatrix (φ t))
        - atFactor j (1 - rankOneMatrix (φ t)) * atFactor j (hartreeMatrix h w (φ t)))) t := by
  set f := φ t with hf
  set H := hartreeMatrix h w f with hH
  set c : ℂ := -(Complex.I / ħ) with hc
  have hHh : Hᴴ = H := isHermitian_hartreeMatrix hh w f
  have hd : HasDerivAt φ (c • toEuclideanCLM (𝕜 := ℂ) H f) t := hφ.hasDerivAt t
  -- the derivative of `|φ⟩⟨φ|`, entry by entry
  have hcomp : ∀ a, HasDerivAt (fun s => φ s a) (c * (H *ᵥ f) a) t := fun a =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℂ) a).hasFDerivAt.comp_hasDerivAt t hd
  have hR : ∀ a b, (c • (H * rankOneMatrix f - rankOneMatrix f * H)) a b
      = c * (H *ᵥ f) a * conj (f b) + f a * conj (c * (H *ᵥ f) b) := by
    intro a b
    have h1 : (H * rankOneMatrix f) a b = (H *ᵥ f) a * conj (f b) := by
      rw [rankOneMatrix, mul_vecMulVec]
      rfl
    have h2 : (rankOneMatrix f * H) a b = f a * conj ((H *ᵥ f) b) := by
      rw [rankOneMatrix, vecMulVec_mul, vecMulVec_apply]
      congr 1
      have := congrFun (star_mulVec H f.ofLp) b
      rw [hHh] at this
      exact this.symm
    have hcc : conj c = -c := by
      rw [hc, map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [Matrix.smul_apply, Matrix.sub_apply, h1, h2, smul_eq_mul, map_mul, hcc]
    ring
  set L : Matrix ι ι ℂ →L[ℝ] (PowerSpace ι N →L[ℂ] PowerSpace ι N) :=
    LinearMap.toContinuousLinearMap ((atFactor j).toAlgHom.toLinearMap.restrictScalars ℝ) with hL
  have hL' : ∀ A, L A = atFactor j A := fun _ => rfl
  have hsingle : ∀ A : Matrix ι ι ℂ, L A = ∑ a, ∑ b, A a b • atFactor j (single a b 1) := by
    intro A
    rw [hL']
    conv_lhs => rw [matrix_eq_sum_single A]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← map_smul, smul_single, smul_eq_mul, mul_one]
  have hrank : HasDerivAt (fun s => atFactor j (rankOneMatrix (φ s)))
      (L (c • (H * rankOneMatrix f - rankOneMatrix f * H))) t := by
    have h1 : HasDerivAt (fun s => ∑ a, ∑ b, rankOneMatrix (φ s) a b • atFactor j (single a b 1))
        (∑ a, ∑ b, (c • (H * rankOneMatrix f - rankOneMatrix f * H)) a b
          • atFactor j (single a b 1)) t := by
      refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
      have h2 : HasDerivAt (fun s => rankOneMatrix (φ s) a b)
          ((c • (H * rankOneMatrix f - rankOneMatrix f * H)) a b) t := by
        rw [hR]
        exact (hcomp a).mul (hcomp b).star
      exact h2.smul_const (atFactor (N := N) j (single a b 1))
    rw [hsingle]
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    exact hsingle _
  have h2 := hrank.const_sub 1
  have hfun : (fun s => atFactor j (1 - rankOneMatrix (φ s)))
      = fun s => 1 - atFactor j (rankOneMatrix (φ s)) := by
    funext s
    rw [map_sub, map_one]
  rw [hfun]
  refine h2.congr_deriv ?_
  rw [hL', map_smul, map_sub, map_mul, map_mul, map_sub, map_one]
  refine (smul_neg _ _).symm.trans (congrArg (c • ·) ?_)
  rw [mul_sub, sub_mul, mul_one, one_mul]
  abel

/-- The Hamiltonian minus the one-particle Hamiltonian of the condensate for the particle `j`
consists of a part that commutes with the operators on the particle `j`, and of the fluctuation. -/
theorem exists_commute_add_fluctuation (hN : 2 ≤ N) (hw : ∀ a b, w a b = w b a)
    (f : EuclideanSpace ℂ ι) (j : Fin N) :
    ∃ R : PowerSpace ι N →L[ℂ] PowerSpace ι N,
      (∀ B : Matrix ι ι ℂ, Commute R (atFactor j B)) ∧
        nBodyOperator h w - atFactor j (hartreeMatrix h w f)
          = R + coordMul (fluctuation w f j) := by
  set rest : (Fin N → ι) → ℝ := fun x =>
    interaction w x - ((N : ℝ) - 1)⁻¹ * ∑ k ∈ Finset.univ.erase j, w (x j) (x k) with hrest
  refine ⟨(∑ i ∈ Finset.univ.erase j, atFactor i h) + coordMul rest, fun B => ?_, ?_⟩
  · refine Commute.add_left (Commute.sum_left _ _ _ fun i hi => ?_)
      (commute_coordMul_atFactor (fun x a => ?_) B)
    · exact commute_atFactor (Finset.ne_of_mem_erase hi) h B
    have hsplit : ∀ y : Fin N → ι, 2 * ∑ i, ∑ k ∈ Finset.Ioi i, w (y i) (y k)
        = 2 * ∑ k ∈ Finset.univ.erase j, w (y j) (y k)
          + ∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase j).erase i, w (y i) (y k) := by
      intro y
      have h1 : ∀ i : Fin N, ∑ k, (if i = k then 0 else w (y i) (y k))
          = ∑ k ∈ Finset.univ.erase i, w (y i) (y k) := by
        intro i
        rw [← Finset.sum_erase Finset.univ (a := i) (by simp)]
        exact Finset.sum_congr rfl fun k hk => by
          rw [ite_eq_right (Finset.ne_of_mem_erase hk).symm]
      have h2 : ∀ i ∈ Finset.univ.erase j, ∑ k ∈ Finset.univ.erase i, w (y i) (y k)
          = w (y j) (y i) + ∑ k ∈ (Finset.univ.erase j).erase i, w (y i) (y k) := by
        intro i hi
        have hj : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hi).symm, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hj, Finset.erase_right_comm, hw]
      rw [two_mul_sum_Ioi _ fun _ _ => hw _ _]
      simp only [h1]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sum_congr rfl h2,
        Finset.sum_add_distrib]
      ring
    have hind : ∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase j).erase i,
          w (Function.update x j a i) (Function.update x j a k)
        = ∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase j).erase i, w (x i) (x k) :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
          Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))]
    have h1 := hsplit x
    have h2 := hsplit (Function.update x j a)
    rw [hind] at h2
    simp only [hrest, interaction]
    linear_combination ((N : ℝ) - 1)⁻¹ / 2 * h2 - ((N : ℝ) - 1)⁻¹ / 2 * h1
  · have hV : atFactor j (hartreeMatrix h w f)
        = atFactor j h + coordMul fun x => meanPotential w f (x j) := by
      rw [hartreeMatrix, map_add, atFactor_diagonal]
    have hfl : coordMul (interaction w) - coordMul (fun x => meanPotential w f (x j))
        = coordMul rest + coordMul (fluctuation w f j) := by
      refine ContinuousLinearMap.ext fun ψ => PiLp.ext fun x => ?_
      simp only [_root_.sub_apply, _root_.add_apply, PiLp.sub_apply, PiLp.add_apply,
        coordMul_apply, ← sub_mul, ← add_mul, ← Complex.ofReal_sub, ← Complex.ofReal_add]
      congr 2
      have hN1 : (N : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      have hcard : ((Finset.univ.erase j).card : ℝ) = N - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub (by lia), Nat.cast_one]
      simp only [hrest, fluctuation, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
      field_simp
      ring
    rw [nBodyOperator, hV, ← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      add_assoc (∑ i ∈ Finset.univ.erase j, atFactor i h) (coordMul rest), ← hfl]
    abel

/-- **The derivative of the fraction outside the condensate**: only the fluctuation of the
interaction contributes,
`d/dt ‖q_j ψ‖² = -(2/ħ) Im ⟨p_j ψ, A_j q_j ψ⟩`. -/
theorem hasDerivAt_norm_sq_orthogonal (hN : 2 ≤ N) {hh : h.IsHermitian}
    (hw : ∀ a b, w a b = w b a) {ψ : ℝ → PowerSpace ι N}
    (hψ : IsSchrodingerEvolution ħ (nBodyHamiltonian N hh w) ψ) (hφ : SolvesHartree ħ h w φ)
    (h1 : ∀ t, ‖φ t‖ = 1) (j : Fin N) (t : ℝ) :
    HasDerivAt (fun s => ‖atFactor j (1 - rankOneMatrix (φ s)) (ψ s)‖ ^ 2)
      (-(2 / ħ) * (⟪atFactor j (rankOneMatrix (φ t)) (ψ t),
        coordMul (fluctuation w (φ t) j)
          (atFactor j (1 - rankOneMatrix (φ t)) (ψ t))⟫_ℂ).im) t := by
  obtain ⟨R, hR, hKG⟩ := exists_commute_add_fluctuation (h := h) hN hw (φ t) j
  have hQsa : IsSelfAdjoint (atFactor (N := N) j (1 - rankOneMatrix (φ t))) :=
    (isStarProjection_rankOneMatrix (h1 t)).one_sub.isSelfAdjoint.map (atFactor j)
  have hGsa : IsSelfAdjoint (atFactor (N := N) j (hartreeMatrix h w (φ t))) := by
    have : IsSelfAdjoint (hartreeMatrix h w (φ t)) := isHermitian_hartreeMatrix hh w (φ t)
    exact this.map (atFactor j)
  have hψd : HasDerivAt ψ ((-(Complex.I / ħ)) • nBodyOperator h w (ψ t)) t := by
    have hħ : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hψ.hbar_pos.ne'
    have hi : -(Complex.I / ħ) * (Complex.I * ħ) = 1 := by
      field_simp
      rw [Complex.I_sq, neg_neg]
    have hs : (Complex.I * ħ) • deriv ψ t = nBodyOperator h w (ψ t) := hψ.schrodinger t
    rw [← hs, smul_smul, hi, one_smul]
    exact (hψ.differentiable t).hasDerivAt
  have hQd := hφ.hasDerivAt_orthogonal (N := N) hh j t
  have happ := ((ContinuousLinearMap.restrictScalarsL ℂ (PowerSpace ι N) (PowerSpace ι N) ℝ ℝ
    ).hasFDerivAt.comp_hasDerivAt t hQd).clm_apply hψd
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hψd.inner ℂ happ)
  have hfun : (fun s => ‖atFactor j (1 - rankOneMatrix (φ s)) (ψ s)‖ ^ 2)
      = fun s => (⟪ψ s, atFactor j (1 - rankOneMatrix (φ s)) (ψ s)⟫_ℂ).re := by
    funext s
    rw [← norm_sq_atFactor_of_isStarProjection (isStarProjection_rankOneMatrix (h1 s)).one_sub,
      Complex.ofReal_re]
  rw [hfun]
  have hPQ : atFactor (N := N) j (rankOneMatrix (φ t)) (ψ t)
      + atFactor j (1 - rankOneMatrix (φ t)) (ψ t) = ψ t := by
    rw [map_sub, map_one, _root_.sub_apply, one_apply_eq_self, add_sub_cancel]
  exact hd.congr_deriv (re_inner_commutator_evolution ħ (nBodyHamiltonian N hh w).2 hGsa hQsa
    (isSelfAdjoint_coordMul _) (hR _) hKG hPQ)

/-! ### The estimate -/

omit [DecidableEq ι] in
theorem abs_meanPotential_le (hM : ∀ a b, |w a b| ≤ M) {f : EuclideanSpace ℂ ι} (hf : ‖f‖ = 1)
    (a : ι) : |meanPotential w f a| ≤ M := by
  have h1 : ∑ b, ‖f b‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hf, one_pow]
  calc |meanPotential w f a| ≤ ∑ b, |w a b * ‖f b‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b, M * ‖f b‖ ^ 2 := Finset.sum_le_sum fun b _ => by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖f b‖)]
        exact mul_le_mul_of_nonneg_right (hM a b) (sq_nonneg _)
    _ = M := by rw [← Finset.mul_sum, h1, mul_one]

/-- The key identity of the projection on the condensate: between two projections `p_k`, the
interaction of the particles `j` and `k` is the potential of the condensate at `x_j`. -/
theorem rankOne_mul_pair_mul_rankOne {f : EuclideanSpace ℂ ι} (hf : ‖f‖ = 1) {j k : Fin N}
    (hjk : j ≠ k) (w : ι → ι → ℝ) :
    atFactor k (rankOneMatrix f) * coordMul (fun x => w (x j) (x k))
        * atFactor k (rankOneMatrix f)
      = coordMul (fun x => meanPotential w f (x j)) * atFactor k (rankOneMatrix f) := by
  have hff : ∑ b, conj (f b) * f b = 1 := by
    have : ⟪f, f⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hf]
      simp
    rw [← this, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun b _ => by rw [RCLike.inner_apply, mul_comm]
  refine ContinuousLinearMap.ext fun ψ => PiLp.ext fun x => ?_
  simp only [mul_apply_eq_comp, atFactor_rankOneMatrix_apply, coordMul_apply,
    Function.update_self, Function.update_of_ne hjk, Function.update_idem]
  set S := ∑ a, conj (f a) * ψ (Function.update x k a) with hS
  have : ∑ a, conj (f a) * ((w (x j) a : ℂ) * (f a * S)) = meanPotential w f (x j) * S := by
    rw [meanPotential, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
    ring
  rw [this]
  ring

/-- **The estimate of Pickl**: for a symmetric normalized `ψ`, the term that changes the depletion
`α = ‖q_j ψ‖²` obeys `2 |⟨p_j ψ, A_j q_j ψ⟩| ≤ M (6 α + 1/(N-1))`. -/
theorem abs_interaction_term_le (hN : 2 ≤ N) (hM : ∀ a b, |w a b| ≤ M)
    {f : EuclideanSpace ℂ ι} (hf : ‖f‖ = 1) {ψ : PowerSpace ι N} (hψ : IsSymmetricVector ψ)
    (h1 : ‖ψ‖ = 1) (j : Fin N) :
    2 * ‖⟪atFactor j (rankOneMatrix f) ψ,
        coordMul (fluctuation w f j) (atFactor j (1 - rankOneMatrix f) ψ)⟫_ℂ‖
      ≤ M * (6 * ‖atFactor j (1 - rankOneMatrix f) ψ‖ ^ 2 + 1 / ((N : ℝ) - 1)) := by
  have hM0 : 0 ≤ M := by
    have : Nonempty ι := by
      by_contra hn
      rw [not_nonempty_iff] at hn
      have : f = 0 := Subsingleton.elim _ _
      rw [this, norm_zero] at hf
      exact zero_ne_one hf
    obtain ⟨a⟩ := this
    exact (abs_nonneg _).trans (hM a a)
  have hPs := isStarProjection_rankOneMatrix hf
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  set s := Finset.univ.erase j with hs
  have hks : ∀ k ∈ s, j ≠ k := fun k hk => (Finset.ne_of_mem_erase hk).symm
  have hcard : (s.card : ℝ) = (N : ℝ) - 1 := by
    rw [hs, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by lia), Nat.cast_one]
  have hne : s.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < s.card := hcard ▸ hN1
    exact_mod_cast this
  have hq : ∀ k : Fin N, (1 : PowerSpace ι N →L[ℂ] PowerSpace ι N) - atFactor k (rankOneMatrix f)
      = atFactor k (1 - rankOneMatrix f) := fun k => by rw [map_sub, map_one]
  have h := norm_sum_inner_sub_le (E := PowerSpace ι N) hne (p := atFactor j (rankOneMatrix f))
    (V := coordMul fun x => meanPotential w f (x j)) (P := fun k => atFactor k (rankOneMatrix f))
    (W := fun k => coordMul fun x => w (x j) (x k)) (ψ := ψ) (M := M)
    (β := ‖atFactor j (1 - rankOneMatrix f) ψ‖) hM0 h1.le (hPs.map (atFactor j))
    (fun k _ => hPs.map (atFactor k)) (fun _ _ => isSelfAdjoint_coordMul _)
    (fun _ _ v => norm_coordMul_apply_le hM0 (fun _ => hM _ _) v)
    (fun v => norm_coordMul_apply_le hM0 (fun _ => abs_meanPotential_le hM hf _) v)
    (by rw [hq]) (fun k _ => by rw [hq]; exact hψ.norm_atFactor_eq _ k j)
    (fun k hk => commute_atFactor (hks k hk) _ _)
    (fun _ _ _ _ hkl => commute_atFactor hkl _ _)
    (fun k _ l hl hkl => commute_coordMul_atFactor
      (fun x a => by rw [Function.update_of_ne (hks l hl), Function.update_of_ne hkl]) _)
    (fun k hk => commute_coordMul_atFactor
      (fun x a => by rw [Function.update_of_ne (hks k hk)]) _)
    (fun k hk => rankOne_mul_pair_mul_rankOne hf (hks k hk) w)
  rw [hq, hcard] at h
  have hA : coordMul (fluctuation w f j) = ((((N : ℝ) - 1)⁻¹ : ℝ) : ℂ)
      • ∑ k ∈ s, ((coordMul fun x => w (x j) (x k))
        - coordMul fun x => meanPotential w f (x j)) := by
    refine ContinuousLinearMap.ext fun u => PiLp.ext fun x => ?_
    simp only [_root_.smul_apply, _root_.sum_apply, _root_.sub_apply, PiLp.smul_apply,
      WithLp.ofLp_sum, Finset.sum_apply, PiLp.sub_apply, coordMul_apply, smul_eq_mul, ← sub_mul,
      ← Finset.sum_mul, fluctuation, ← hs, Complex.ofReal_mul, Complex.ofReal_sum,
      Complex.ofReal_sub, mul_assoc]
  rw [hA, _root_.smul_apply, inner_smul_right, _root_.sum_apply, inner_sum, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hN1.le)]
  have h2 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hN1.le)
  refine (mul_le_mul_of_nonneg_left h2 zero_le_two).trans_eq ?_
  have := hN1.ne'
  field_simp
  ring

/-! ### The main theorem -/

/-- **The condensate stays a condensate and follows the equation of Hartree.** Let `ψ` solve the
Schrödinger equation of `N ≥ 2` bosons with `H_N`, symmetric and normalized at time `0`, and let
`φ` solve the equation of Hartree with `‖φ 0‖ = 1`. If `|w| ≤ M`, the fraction `α` of the particles
outside the state `φ` obeys `α t ≤ e^{6M|t|/ħ} α 0 + (e^{6M|t|/ħ} - 1)/(6(N-1))`. -/
theorem depletion_le (hN : 2 ≤ N) {hh : h.IsHermitian} (hw : ∀ a b, w a b = w b a)
    (hM : ∀ a b, |w a b| ≤ M) {ψ : ℝ → PowerSpace ι N}
    (hψ : IsSchrodingerEvolution ħ (nBodyHamiltonian N hh w) ψ) (hsym : IsSymmetricVector (ψ 0))
    (hψ1 : ‖ψ 0‖ = 1) (hφ : SolvesHartree ħ h w φ) (hφ1 : ‖φ 0‖ = 1) (t : ℝ) :
    depletion (φ t) (ψ t) ≤ Real.exp (6 * M * |t| / ħ) * depletion (φ 0) (ψ 0)
      + (Real.exp (6 * M * |t| / ħ) - 1) / (6 * ((N : ℝ) - 1)) := by
  set j : Fin N := ⟨0, by lia⟩ with hj
  have hħ := hψ.hbar_pos
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h1 : ∀ s, ‖φ s‖ = 1 := fun s => (hφ.norm_eq hh s 0).trans hφ1
  have hs : ∀ s, IsSymmetricVector (ψ s) := isSymmetricVector_of_schrodinger hw hψ hsym
  have hn : ∀ s, ‖ψ s‖ = 1 := fun s => (hψ.norm_eq s 0).trans hψ1
  set α : ℝ → ℝ := fun s => ‖atFactor j (1 - rankOneMatrix (φ s)) (ψ s)‖ ^ 2 with hα
  have hαd : ∀ s, depletion (φ s) (ψ s) = α s := fun s =>
    depletion_eq_of_isSymmetricVector (hs s) _ j
  set K : ℝ := 6 * M / ħ with hK
  set c : ℝ := 1 / (6 * ((N : ℝ) - 1)) with hc
  have hder : ∀ s, ∃ a, HasDerivAt α a s ∧ |a| ≤ K * (α s + c) := by
    intro s
    refine ⟨_, hasDerivAt_norm_sq_orthogonal hN hw hψ hφ h1 j s, ?_⟩
    set z := ⟪atFactor j (rankOneMatrix (φ s)) (ψ s),
      coordMul (fluctuation w (φ s) j) (atFactor j (1 - rankOneMatrix (φ s)) (ψ s))⟫_ℂ with hz
    have h3 : 2 * ‖z‖ ≤ M * (6 * α s + 1 / ((N : ℝ) - 1)) :=
      abs_interaction_term_le hN hM (h1 s) (hs s) (hn s) j
    have h6 : K * (α s + c) = (M * (6 * α s + 1 / ((N : ℝ) - 1))) / ħ := by
      have := hN1.ne'
      rw [hK, hc]
      field_simp
    rw [h6, abs_mul, abs_neg, abs_of_pos (div_pos two_pos hħ), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) zero_le_two).trans h3) hħ.le
  choose a ha hab using hder
  have hF : ∀ L s : ℝ, HasDerivAt (fun s => (α s + c) * Real.exp (-(L * s)))
      ((a s - L * (α s + c)) * Real.exp (-(L * s))) s := fun L s => by
    refine (((ha s).add_const c).mul (((hasDerivAt_id' s).const_mul L).fun_neg).exp).congr_deriv ?_
    ring
  -- Gronwall's inequality, forwards and backwards in time
  have h8 : (α t + c) * Real.exp (-(K * |t|)) ≤ α 0 + c := by
    rcases le_total 0 t with ht | ht
    · have h := antitone_of_hasDerivAt_nonpos (hF K) (fun s => mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 ((le_abs_self _).trans (hab s))) (Real.exp_pos _).le) ht
      simpa [abs_of_nonneg ht] using h
    · have h := monotone_of_hasDerivAt_nonneg (hF (-K)) (fun s => mul_nonneg
        (by linarith [(neg_le_abs _).trans (hab s)]) (Real.exp_pos _).le) ht
      simpa [abs_of_nonpos ht] using h
  have h10 := mul_le_mul_of_nonneg_right h8 (Real.exp_pos (K * |t|)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h10
  have h12 : 6 * M * |t| / ħ = K * |t| := by rw [hK]; ring
  have h13 : (Real.exp (K * |t|) - 1) / (6 * ((N : ℝ) - 1)) = (Real.exp (K * |t|) - 1) * c := by
    rw [hc, mul_one_div]
  rw [hαd, hαd, h12, h13]
  linarith
/-- If all particles start in the state `φ 0`, then `α t ≤ (e^{6Mt/ħ} - 1)/(6(N-1))`: the depletion
is of order `1/N` at every fixed time. -/
theorem depletion_le_of_productState (hN : 2 ≤ N) {hh : h.IsHermitian}
    (hw : ∀ a b, w a b = w b a) (hM : ∀ a b, |w a b| ≤ M) {ψ : ℝ → PowerSpace ι N}
    (hψ : IsSchrodingerEvolution ħ (nBodyHamiltonian N hh w) ψ) (hφ : SolvesHartree ħ h w φ)
    (hφ1 : ‖φ 0‖ = 1) (h0 : ψ 0 = productState N (φ 0)) (t : ℝ) :
    depletion (φ t) (ψ t) ≤ (Real.exp (6 * M * |t| / ħ) - 1) / (6 * ((N : ℝ) - 1)) := by
  have hsym : IsSymmetricVector (ψ 0) := by
    rw [h0]
    exact isSymmetricVector_productState _
  have hnorm : ‖ψ 0‖ = 1 := by
    rw [h0]
    exact norm_productState hφ1
  have hzero : depletion (φ 0) (ψ 0) = 0 := by
    rw [h0]
    exact depletion_productState hφ1
  have h1 := depletion_le hN hw hM hψ hsym hnorm hφ hφ1 t
  rwa [hzero, mul_zero, zero_add] at h1

/-- **The limit of many particles**: if the particles start in the state `φ 0`, the fraction
outside the state `φ t` tends to `0` as `N → ∞`. -/
theorem tendsto_depletion {hh : h.IsHermitian} (hw : ∀ a b, w a b = w b a)
    (hM : ∀ a b, |w a b| ≤ M) (hφ : SolvesHartree ħ h w φ) (hφ1 : ‖φ 0‖ = 1)
    {ψ : (n : ℕ) → ℝ → PowerSpace ι (n + 2)}
    (hψ : ∀ n, IsSchrodingerEvolution ħ (nBodyHamiltonian (n + 2) hh w) (ψ n))
    (h0 : ∀ n, ψ n 0 = productState (n + 2) (φ 0)) (t : ℝ) :
    Tendsto (fun n => depletion (φ t) (ψ n t)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => (Real.exp (6 * M * |t| / ħ) - 1) / 6 * (1 / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      ((Real.exp (6 * M * |t| / ħ) - 1) / 6)
  refine squeeze_zero (fun n => depletion_nonneg _ _) (fun n => ?_) hlim
  refine (depletion_le_of_productState (by lia) hw hM (hψ n) hφ hφ1 (h0 n) t).trans_eq ?_
  have h1 : ((n + 2 : ℕ) : ℝ) - 1 = n + 1 := by push_cast; ring
  rw [h1]
  field_simp

end PhysicsMath.CondensedMatter.BoseCondensate
