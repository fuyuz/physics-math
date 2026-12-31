module

public import PhysicsMath.CondensedMatter.QuantumSpinHall.EdgeStates
public import PhysicsMath.QuantumMechanics.TimeReversal.Kramers

/-!
# The helical edge states of a quantum spin Hall insulator

The half plane version of the model of Bernevig, Hughes and Zhang (`BernevigHughesZhang`) is the
direct sum of the edge Hamiltonian of `EdgeStates` for one spin and of its time reversed one for
the other. It has two edge states, of energies `-sin k` and `+sin k`: they move in opposite
directions, and time reversal exchanges them. At the crossing momenta `k = 0` or `k = π` they form
a **Kramers pair**, so no perturbation of the edge with time reversal symmetry couples them or
splits them in first order.

## Physical assumptions
Those of `EdgeStates`, for two spin states. The perturbation is a bounded symmetric operator at
fixed edge momentum that commutes with time reversal; it may mix the spins.

## Main definitions
- `edgeTimeReversal`: `Θ(x, y) = (-ȳ, x̄)`
- `helicalEdgeHamiltonian m k`

## Main results
- `edgeTimeReversal_helicalEdgeHamiltonian`: `Θ H(k) = H(-k) Θ`
- `helicalEdgeHamiltonian_upState`, `helicalEdgeHamiltonian_downState`: the energies `∓sin k`
- `edgeTimeReversal_upState`: the two states are time reversed
- `no_backscattering`: **no gap opens at the crossing in first order**

## Not covered
Interactions, which can scatter two electrons at once; magnetic impurities, which break time
reversal symmetry; second order perturbation theory of the continuum of bulk states.

## References
- C. L. Kane, E. J. Mele, *Quantum spin Hall effect in graphene*, Phys. Rev. Lett. **95**, 226801
  (2005)
- C. Wu, B. A. Bernevig, S.-C. Zhang, *Helical liquid and the edge of quantum spin Hall systems*,
  Phys. Rev. Lett. **96**, 106401 (2006)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumSpinHall

open Complex
open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.QuantumMechanics.TimeReversal
open scoped Real ComplexConjugate InnerProductSpace

/-- The states of the half plane with both spins: the first component is spin up. -/
abbrev SpinfulChain := WithLp 2 (ChainSpace × ChainSpace)

/-- Complex conjugation of the amplitudes. -/
noncomputable def conjChain : ChainSpace ≃ₗᵢ⋆[ℂ] ChainSpace where
  toFun x := WithLp.toLp 2 (star x.fst, star x.snd)
  invFun x := WithLp.toLp 2 (star x.fst, star x.snd)
  map_add' x y := by
    refine chainSpace_ext ?_ ?_
    exacts [star_add x.fst y.fst, star_add x.snd y.snd]
  map_smul' c x := by
    refine chainSpace_ext ?_ ?_
    exacts [star_smul c x.fst, star_smul c x.snd]
  left_inv x := chainSpace_ext (star_star x.fst) (star_star x.snd)
  right_inv x := chainSpace_ext (star_star x.fst) (star_star x.snd)
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.toLp_fst,
      WithLp.toLp_snd]
    rw [norm_star, norm_star]

theorem conjChain_conjChain (x : ChainSpace) : conjChain (conjChain x) = x :=
  chainSpace_ext (star_star x.fst) (star_star x.snd)

/-- **Time reversal** `Θ(x, y) = (-ȳ, x̄)`. -/
noncomputable def edgeTimeReversal : SpinfulChain ≃ₗᵢ⋆[ℂ] SpinfulChain where
  toFun x := WithLp.toLp 2 (-conjChain x.snd, conjChain x.fst)
  invFun x := WithLp.toLp 2 (conjChain x.snd, -conjChain x.fst)
  map_add' x y := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change -conjChain (x.snd + y.snd) = -conjChain x.snd + -conjChain y.snd
      rw [map_add, neg_add]
    · exact map_add conjChain x.fst y.fst
  map_smul' c x := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change -conjChain (c • x.snd) = conj c • -conjChain x.snd
      rw [conjChain.map_smulₛₗ, smul_neg]
    · exact conjChain.map_smulₛₗ c x.fst
  left_inv x := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · exact conjChain_conjChain x.fst
    · change -conjChain (-conjChain x.snd) = x.snd
      rw [map_neg, neg_neg, conjChain_conjChain]
  right_inv x := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change -conjChain (-conjChain x.fst) = x.fst
      rw [map_neg, neg_neg, conjChain_conjChain]
    · exact conjChain_conjChain x.snd
  norm_map' x := by
    have e := WithLp.prod_norm_sq_eq_of_L2 (α := ChainSpace) (β := ChainSpace)
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), e, e]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.toLp_fst,
      WithLp.toLp_snd]
    rw [norm_neg, conjChain.norm_map, conjChain.norm_map, add_comm]

theorem edgeTimeReversal_sq (x : SpinfulChain) : edgeTimeReversal (edgeTimeReversal x) = -x := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change -conjChain (conjChain x.fst) = -x.fst
    rw [conjChain_conjChain]
  · change conjChain (-conjChain x.snd) = -x.snd
    rw [map_neg, conjChain_conjChain]

/-- The Hamiltonian of the spin down, `conj ∘ H(-k) ∘ conj`. -/
noncomputable def spinDownEdge (m k : ℝ) : ChainSpace →ₗ[ℂ] ChainSpace where
  toFun x := conjChain (edgeHamiltonian m (-k) (conjChain x))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' c x := by
    rw [conjChain.map_smulₛₗ, map_smul, conjChain.map_smulₛₗ, conj_conj, RingHom.id_apply]

/-- The **Hamiltonian of the half plane** with both spins. -/
noncomputable def helicalEdgeHamiltonian (m k : ℝ) : SpinfulChain →ₗ[ℂ] SpinfulChain :=
  (WithLp.linearEquiv 2 ℂ (ChainSpace × ChainSpace)).symm.toLinearMap ∘ₗ
    ((edgeHamiltonian m k).toLinearMap.prodMap (spinDownEdge m k)) ∘ₗ
      (WithLp.linearEquiv 2 ℂ (ChainSpace × ChainSpace)).toLinearMap

private theorem isSymmetric_edgeHamiltonian (m k : ℝ) :
    (edgeHamiltonian m k).toLinearMap.IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (isSelfAdjoint_edgeHamiltonian m k)

private theorem isSymmetric_spinDownEdge (m k : ℝ) : (spinDownEdge m k).IsSymmetric := by
  intro x y
  have h : ∀ u v : ChainSpace, ⟪conjChain u, v⟫_ℂ = ⟪conjChain v, u⟫_ℂ := fun u v => by
    have := PhysicsMath.Mathematics.inner_antiunitary conjChain u (conjChain v)
    rwa [conjChain_conjChain] at this
  have h' : ∀ u v : ChainSpace, ⟪u, conjChain v⟫_ℂ = ⟪v, conjChain u⟫_ℂ := fun u v => by
    rw [← inner_conj_symm, h, inner_conj_symm]
  change ⟪conjChain (edgeHamiltonian m (-k) (conjChain x)), y⟫_ℂ
    = ⟪x, conjChain (edgeHamiltonian m (-k) (conjChain y))⟫_ℂ
  have hs : ⟪edgeHamiltonian m (-k) (conjChain y), conjChain x⟫_ℂ
      = ⟪conjChain y, edgeHamiltonian m (-k) (conjChain x)⟫_ℂ :=
    isSymmetric_edgeHamiltonian m (-k) _ _
  rw [h, h', ← hs]

theorem isSymmetric_helicalEdgeHamiltonian (m k : ℝ) :
    (helicalEdgeHamiltonian m k).IsSymmetric := by
  intro x y
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  exact congrArg₂ (· + ·) (isSymmetric_edgeHamiltonian m k x.fst y.fst)
    (isSymmetric_spinDownEdge m k x.snd y.snd)

/-- **Time reversal symmetry** of the half plane: `Θ H(k) = H(-k) Θ`. -/
theorem edgeTimeReversal_helicalEdgeHamiltonian (m k : ℝ) (x : SpinfulChain) :
    edgeTimeReversal (helicalEdgeHamiltonian m k x)
      = helicalEdgeHamiltonian m (-k) (edgeTimeReversal x) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change -conjChain (conjChain (edgeHamiltonian m (-k) (conjChain x.snd)))
      = edgeHamiltonian m (-k) (-conjChain x.snd)
    rw [conjChain_conjChain, map_neg]
  · change conjChain (edgeHamiltonian m k x.fst)
      = conjChain (edgeHamiltonian m (- -k) (conjChain (conjChain x.fst)))
    rw [neg_neg, conjChain_conjChain]

/-- The edge state of the spin up. -/
noncomputable def upState (m k : ℝ) : SpinfulChain := WithLp.toLp 2 (edgeState m k, 0)

/-- The edge state of the spin down. -/
noncomputable def downState (m k : ℝ) : SpinfulChain :=
  WithLp.toLp 2 (0, conjChain (edgeState m (-k)))

/-- **The edge state of the spin up has the energy `-sin k`.** -/
theorem helicalEdgeHamiltonian_upState {m k : ℝ} (h : |m - Real.cos k| < 1) :
    helicalEdgeHamiltonian m k (upState m k) = (-(Real.sin k) : ℂ) • upState m k := by
  refine WithLp.ofLp_injective 2 (Prod.ext (edgeHamiltonian_edgeState h) ?_)
  change spinDownEdge m k 0 = (-(Real.sin k) : ℂ) • (0 : ChainSpace)
  rw [map_zero, smul_zero]

/-- **The edge state of the spin down has the energy `+sin k`**: it moves in the opposite
direction. -/
theorem helicalEdgeHamiltonian_downState {m k : ℝ} (h : |m - Real.cos k| < 1) :
    helicalEdgeHamiltonian m k (downState m k) = (Real.sin k : ℂ) • downState m k := by
  have h' : |m - Real.cos (-k)| < 1 := by rwa [Real.cos_neg]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change edgeHamiltonian m k 0 = (Real.sin k : ℂ) • (0 : ChainSpace)
    rw [map_zero, smul_zero]
  · change conjChain (edgeHamiltonian m (-k) (conjChain (conjChain (edgeState m (-k)))))
      = (Real.sin k : ℂ) • conjChain (edgeState m (-k))
    rw [conjChain_conjChain, edgeHamiltonian_edgeState h', conjChain.map_smulₛₗ, map_neg,
      conj_ofReal, Real.sin_neg, ofReal_neg, neg_neg]

/-- **Time reversal exchanges the two edge states.** -/
theorem edgeTimeReversal_upState (m k : ℝ) :
    edgeTimeReversal (upState m k) = downState m (-k) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change -conjChain 0 = 0
    rw [map_zero, neg_zero]
  · change conjChain (edgeState m k) = conjChain (edgeState m (- -k))
    rw [neg_neg]

/-- **No backscattering**: a symmetric perturbation `V` that commutes with time reversal, possibly
mixing the spins, has no matrix element between a state `ψ` and `Θψ`, and the same expectation
value in both. For the edge states at a crossing, which form a Kramers pair, this means that **no
gap opens in first order**. -/
theorem no_backscattering {V : SpinfulChain →ₗ[ℂ] SpinfulChain} (hV : V.IsSymmetric)
    (hc : ∀ x, edgeTimeReversal (V x) = V (edgeTimeReversal x)) (ψ : SpinfulChain) :
    ⟪edgeTimeReversal ψ, V ψ⟫_ℂ = 0
      ∧ ⟪edgeTimeReversal ψ, V (edgeTimeReversal ψ)⟫_ℂ = ⟪ψ, V ψ⟫_ℂ :=
  ⟨inner_timeReversed_perturbation edgeTimeReversal_sq hV hc ψ,
    inner_perturbation_timeReversed hV hc ψ⟩

/-- **The two edge states at `k = 0` or `k = π` are a Kramers pair**: every state of the perturbed
edge `H(k) + V` with time reversal symmetry has an orthogonal partner of the same energy. -/
theorem exists_edge_kramers_partner {m k : ℝ} (hk : k = 0 ∨ k = π)
    {V : SpinfulChain →ₗ[ℂ] SpinfulChain} (hV : V.IsSymmetric)
    (hc : ∀ x, edgeTimeReversal (V x) = V (edgeTimeReversal x)) {E : ℂ} {ψ : SpinfulChain}
    (h : (helicalEdgeHamiltonian m k + V) ψ = E • ψ) (h0 : ψ ≠ 0) :
    (helicalEdgeHamiltonian m k + V) (edgeTimeReversal ψ) = E • edgeTimeReversal ψ
      ∧ ⟪ψ, edgeTimeReversal ψ⟫_ℂ = 0 ∧ LinearIndependent ℂ ![ψ, edgeTimeReversal ψ] := by
  have hH : ∀ x, helicalEdgeHamiltonian m (-k) x = helicalEdgeHamiltonian m k x := by
    intro x
    rcases hk with rfl | rfl
    · rw [neg_zero]
    have e : ∀ y, edgeHamiltonian m (-π) y = edgeHamiltonian m π y := fun y => by
      have : chiralHamiltonian m (-π) = chiralHamiltonian m π := by
        simp only [chiralHamiltonian, Real.cos_neg, Real.sin_neg, Real.sin_pi, neg_zero]
      rw [edgeHamiltonian, edgeHamiltonian, this]
    refine WithLp.ofLp_injective 2 (Prod.ext (e x.fst) ?_)
    change conjChain (edgeHamiltonian m (- -π) (conjChain x.snd))
      = conjChain (edgeHamiltonian m (-π) (conjChain x.snd))
    rw [neg_neg, e]
  refine exists_kramers_partner edgeTimeReversal_sq
    ((isSymmetric_helicalEdgeHamiltonian m k).add hV) (fun x => ?_) h h0
  rw [LinearMap.add_apply, LinearMap.add_apply, map_add, hc,
    edgeTimeReversal_helicalEdgeHamiltonian, hH]

end PhysicsMath.CondensedMatter.QuantumSpinHall
