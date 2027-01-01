module

public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import PhysicsMath.QuantumFieldTheory.DiracField.Hamiltonian

/-!
# The solutions of the Dirac equation and their symmetries

The solutions of the free Dirac equation of mass `M > 0` form `L = L²(ℝ³; ℂ^m)` in momentum
space. `P(ξ)` gives the projection onto the solutions of positive energy, and the translations of
spacetime act by the multiplication with `e^{-2πiξ·y} e^{ih(ξ)τ}`, which commutes with it.

## Physical assumptions
- The single-particle space `L²(ℝ³; ℂ^m)` with the Hamiltonian `hamil`.

## Main definitions
- `Solutions m`, `positiveSubspace α β M`
- `shiftEquiv h hM a`: the translation by `a = (τ, y)`
- `evolutionGroup h hM`: the time evolution

## Main results
- `starProjection_positiveSubspace`
- `shiftEquiv_add`, `continuous_shiftEquiv`, `shiftEquiv_commute`
- `tendsto_inner_shiftEquiv_space`

## References
- P. A. M. Dirac, *A theory of electrons and protons*, Proc. R. Soc. Lond. A **126**, 360 (1930)
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set Matrix SchwartzMap FourierTransform TopologicalSpace
open PhysicsMath.Mathematics PhysicsMath.ParticlePhysics.DiracEquation
open PhysicsMath.QuantumFieldTheory.FreeField
open scoped InnerProductSpace ComplexConjugate Real Topology ContDiff Distributions

namespace PhysicsMath.QuantumFieldTheory.DiracField

variable {m : Type} [Fintype m] [DecidableEq m]

variable {α : Fin 3 → Matrix m m ℂ} {β : Matrix m m ℂ} {M : ℝ}

/-! ### The space of solutions -/

/-- The solutions of **positive energy**: the functions with `P u = u`. -/
def positiveSubspace (α : Fin 3 → Matrix m m ℂ) (β : Matrix m m ℂ) (M : ℝ) :
    Submodule ℂ (Solutions m) :=
  (mulFamily (energyProj α β M) - 1 : Solutions m →L[ℂ] Solutions m).ker

instance : CompleteSpace (positiveSubspace α β M) :=
  (ContinuousLinearMap.isClosed_ker
    (mulFamily (energyProj α β M) - 1 : Solutions m →L[ℂ] Solutions m)).completeSpace_coe

theorem mem_positiveSubspace {u : Solutions m} :
    u ∈ positiveSubspace α β M ↔ mulFamily (energyProj α β M) u = u := by
  change mulFamily (energyProj α β M) u - u = 0 ↔ _
  rw [sub_eq_zero]

/-- The orthogonal projection onto the solutions of positive energy is multiplication by
`P(ξ)`. -/
theorem starProjection_positiveSubspace (h : IsHermitianDirac α β) (hM : 0 < M)
    (u : Solutions m) :
    (positiveSubspace α β M).starProjection u = mulFamily (energyProj α β M) u := by
  have hP := isBddContinuous_energyProj h hM
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
  · rw [mem_positiveSubspace, ← mul_apply_eq_comp, ← mulFamily_mul hP hP]
    simp only [energyProj_mul_self h hM]
  · have hs : star (mulFamily (ν := volume) (energyProj α β M)) = mulFamily (energyProj α β M) := by
      rw [star_mulFamily hP]
      simp only [star_energyProj h]
    rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, hs, mem_positiveSubspace.1 hw, sub_self]

/-- The evolution of the solutions as a unitary operator. -/
def evolutionEquiv (h : IsHermitianDirac α β) (hM : 0 < M) (t : ℝ) :
    Solutions m ≃ₗᵢ[ℂ] Solutions m :=
  have key : ∀ (s t : ℝ) (u : Solutions m), mulFamily (evolution α β M s)
      (mulFamily (evolution α β M t) u) = mulFamily (evolution α β M (s + t)) u := by
    intro s t u
    rw [← mul_apply_eq_comp, ← mulFamily_mul (isBddContinuous_evolution h hM s)
      (isBddContinuous_evolution h hM t)]
    simp only [← evolution_add h hM]
  have h0 : ∀ u : Solutions m, mulFamily (evolution α β M 0) u = u := by
    intro u
    simp only [funext (evolution_zero (α := α) (β := β) (M := M)), mulFamily_one,
      one_apply_eq_self]
  { toLinearMap := (mulFamily (evolution α β M t)).toLinearMap
    invFun := mulFamily (evolution α β M (-t))
    left_inv := fun u => by
      change mulFamily _ (mulFamily _ u) = u
      rw [key, neg_add_cancel, h0]
    right_inv := fun u => by
      change mulFamily _ (mulFamily _ u) = u
      rw [key, add_neg_cancel, h0]
    norm_map' := fun u => by
      change ‖mulFamily (evolution α β M t) u‖ = ‖u‖
      have h1 : ⟪mulFamily (evolution α β M t) u, mulFamily (evolution α β M t) u⟫_ℂ
          = ⟪u, u⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          star_mulFamily (isBddContinuous_evolution h hM t)]
        simp only [star_evolution h]
        rw [key, neg_add_cancel, h0]
      rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, h1] }

theorem evolutionEquiv_apply (h : IsHermitianDirac α β) (hM : 0 < M) (t : ℝ) (u : Solutions m) :
    evolutionEquiv h hM t u = mulFamily (evolution α β M t) u := rfl

/-! ### Translations of spacetime -/

/-- The phase `-2π ξ·y` of a translation of space by `y`. -/
def spacePhase (y ξ : Space 3) : ℝ := -(2 * π * ⟪ξ, y⟫_ℝ)

theorem continuous_spacePhase (y : Space 3) : Continuous (spacePhase y) := by
  unfold spacePhase
  fun_prop

/-- The multiplication by `e^{-2πiξ·y} e^{ih(ξ)τ}` for `a = (τ, y)`. -/
def shiftFamily (α : Fin 3 → Matrix m m ℂ) (β : Matrix m m ℂ) (M : ℝ) (a : ℝ × Space 3)
    (ξ : Space 3) : Spinor m →L[ℂ] Spinor m :=
  phaseFamily (spacePhase a.2) 1 ξ * evolution α β M a.1 ξ

theorem isBddContinuous_shiftFamily (h : IsHermitianDirac α β) (hM : 0 < M) (a : ℝ × Space 3) :
    IsBddContinuous (shiftFamily α β M a) :=
  (isBddContinuous_phaseFamily (continuous_spacePhase a.2) 1).mul
    (isBddContinuous_evolution h hM a.1)

theorem shiftFamily_eq_smul (a : ℝ × Space 3) (ξ : Space 3) :
    shiftFamily α β M a ξ
      = Complex.exp ((spacePhase a.2 ξ : ℂ) * Complex.I) • evolution α β M a.1 ξ := by
  rw [shiftFamily, phaseFamily, one_mul, smul_one_mul]

theorem shiftFamily_add (h : IsHermitianDirac α β) (hM : 0 < M) (a b : ℝ × Space 3)
    (ξ : Space 3) :
    shiftFamily α β M (a + b) ξ = shiftFamily α β M a ξ * shiftFamily α β M b ξ := by
  have h1 : Complex.exp ((spacePhase (a.2 + b.2) ξ : ℂ) * Complex.I)
      = Complex.exp ((spacePhase a.2 ξ : ℂ) * Complex.I)
        * Complex.exp ((spacePhase b.2 ξ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [spacePhase, inner_add_right]
    push_cast
    ring
  simp only [shiftFamily_eq_smul, Prod.fst_add, Prod.snd_add, evolution_add h hM, h1,
    smul_mul_smul_comm]

/-- The translation by `a` of the solutions, as a unitary operator. -/
def shiftEquiv (h : IsHermitianDirac α β) (hM : 0 < M) (a : ℝ × Space 3) :
    Solutions m ≃ₗᵢ[ℂ] Solutions m :=
  (evolutionEquiv h hM a.1).trans
    { toLinearMap := (mulFamily (phaseFamily (spacePhase a.2) 1)).toLinearMap
      invFun := mulFamily (phaseFamily (spacePhase a.2) (-1))
      left_inv := fun u => by
        refine Lp.ext ?_
        have hc := continuous_spacePhase a.2
        filter_upwards [mulFamily_phaseFamily_ae hc (-1)
            (mulFamily (phaseFamily (spacePhase a.2) 1) u),
          mulFamily_phaseFamily_ae hc 1 u] with ξ h1 h2
        change (mulFamily (phaseFamily (spacePhase a.2) (-1))
          (mulFamily (phaseFamily (spacePhase a.2) 1) u)) ξ = u ξ
        rw [h1, h2, smul_smul, ← Complex.exp_add]
        simp
      right_inv := fun u => by
        refine Lp.ext ?_
        have hc := continuous_spacePhase a.2
        filter_upwards [mulFamily_phaseFamily_ae hc 1
            (mulFamily (phaseFamily (spacePhase a.2) (-1)) u),
          mulFamily_phaseFamily_ae hc (-1) u] with ξ h1 h2
        change (mulFamily (phaseFamily (spacePhase a.2) 1)
          (mulFamily (phaseFamily (spacePhase a.2) (-1)) u)) ξ = u ξ
        rw [h1, h2, smul_smul, ← Complex.exp_add]
        simp
      norm_map' := fun u => by
        change ‖mulFamily (phaseFamily (spacePhase a.2) 1) u‖ = ‖u‖
        have h1 : ∀ᵐ ξ, ‖mulFamily (phaseFamily (spacePhase a.2) 1) u ξ‖ = ‖u ξ‖ := by
          filter_upwards [mulFamily_phaseFamily_ae (continuous_spacePhase a.2) 1 u] with ξ h1
          rw [h1, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
        exact le_antisymm (Lp.norm_le_norm_of_ae_le (h1.mono fun _ e => e.le))
          (Lp.norm_le_norm_of_ae_le (h1.mono fun _ e => e.ge)) }

theorem shiftEquiv_apply (h : IsHermitianDirac α β) (hM : 0 < M) (a : ℝ × Space 3)
    (u : Solutions m) : shiftEquiv h hM a u = mulFamily (shiftFamily α β M a) u := by
  change mulFamily (phaseFamily (spacePhase a.2) 1) (mulFamily (evolution α β M a.1) u) = _
  rw [← mul_apply_eq_comp, ← mulFamily_mul
    (isBddContinuous_phaseFamily (continuous_spacePhase a.2) 1)
    (isBddContinuous_evolution h hM a.1)]
  rfl

theorem shiftEquiv_add (h : IsHermitianDirac α β) (hM : 0 < M) (a b : ℝ × Space 3) :
    shiftEquiv h hM (a + b) = shiftEquiv h hM a * shiftEquiv h hM b := by
  refine LinearIsometryEquiv.ext fun u => ?_
  change shiftEquiv h hM (a + b) u = shiftEquiv h hM a (shiftEquiv h hM b u)
  simp only [shiftEquiv_apply]
  rw [← mul_apply_eq_comp, ← mulFamily_mul (isBddContinuous_shiftFamily h hM a)
    (isBddContinuous_shiftFamily h hM b)]
  simp only [← shiftFamily_add h hM]

theorem continuous_shiftEquiv (h : IsHermitianDirac α β) (hM : 0 < M) (u : Solutions m) :
    Continuous fun a => shiftEquiv h hM a u := by
  simp only [shiftEquiv_apply]
  refine continuous_mulFamily_apply (isBddContinuous_shiftFamily h hM) (C := 1)
    (fun a ξ => ?_) (fun ξ v => ?_) u
  · rw [shiftFamily_eq_smul, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact norm_evolution_le_one h hM _ _
  · have h1 : Continuous fun a : ℝ × Space 3 =>
        Complex.exp ((spacePhase a.2 ξ : ℂ) * Complex.I) := by
      unfold spacePhase
      fun_prop
    have h2 : ∀ σ : ℝ → ℝ, Continuous σ →
        Continuous fun a : ℝ × Space 3 => freqPhase M (σ a.1) ξ := by
      intro σ hσ
      unfold freqPhase
      fun_prop
    simp only [shiftFamily_eq_smul, evolution, _root_.smul_apply, _root_.add_apply]
    exact h1.smul (((h2 id continuous_id).smul continuous_const).add
      ((h2 _ continuous_neg).smul continuous_const))

theorem shiftEquiv_commute (h : IsHermitianDirac α β) (hM : 0 < M) (a : ℝ × Space 3)
    (u : Solutions m) :
    shiftEquiv h hM a ((positiveSubspace α β M).starProjection u)
      = (positiveSubspace α β M).starProjection (shiftEquiv h hM a u) := by
  have hP := isBddContinuous_energyProj h hM
  have hS := isBddContinuous_shiftFamily h hM a
  simp only [starProjection_positiveSubspace h hM, shiftEquiv_apply, ← mul_apply_eq_comp,
    ← mulFamily_mul hP hS, ← mulFamily_mul hS hP]
  have e : (fun ξ => shiftFamily α β M a ξ * energyProj α β M ξ)
      = fun ξ => energyProj α β M ξ * shiftFamily α β M a ξ := by
    funext ξ
    rw [shiftFamily_eq_smul, smul_mul_assoc, mul_smul_comm, energyProj_mul_evolution h hM]
  rw [e]

theorem shiftEquiv_time (h : IsHermitianDirac α β) (hM : 0 < M) (t : ℝ) (u : Solutions m) :
    shiftEquiv h hM (t, 0) u = mulFamily (evolution α β M t) u := by
  have e : shiftFamily α β M (t, 0) = evolution α β M t := by
    funext ξ
    rw [shiftFamily_eq_smul]
    simp [spacePhase]
  rw [shiftEquiv_apply, e]

/-- The time evolution `t ↦ e^{iht}` of the solutions. -/
def evolutionGroup (h : IsHermitianDirac α β) (hM : 0 < M) : UnitaryGroup (Solutions m) where
  U t := shiftEquiv h hM (t, 0)
  add_apply s t u := by
    have e : ((s + t, 0) : ℝ × Space 3) = (s, 0) + (t, 0) := by
      rw [Prod.mk_add_mk, add_zero]
    rw [e, shiftEquiv_add]
    rfl
  continuous_apply u := (continuous_shiftEquiv h hM u).comp (by fun_prop)

/-- Solutions that are moved far away in space become orthogonal to every solution. -/
theorem tendsto_inner_shiftEquiv_space (h : IsHermitianDirac α β) (hM : 0 < M)
    (u v : Solutions m) :
    Tendsto (fun y : Space 3 => ⟪u, shiftEquiv h hM (0, y) v⟫_ℂ) (cocompact (Space 3))
      (𝓝 0) := by
  refine (tendsto_integral_exp_inner_smul_cocompact fun ξ => ⟪u ξ, v ξ⟫_ℂ).congr fun y => ?_
  have e : shiftFamily α β M (0, y) = phaseFamily (spacePhase y) 1 := by
    funext ξ
    rw [shiftFamily_eq_smul, evolution_zero, phaseFamily, one_mul]
  rw [L2.inner_def, shiftEquiv_apply, e]
  refine integral_congr_ae ?_
  filter_upwards [mulFamily_phaseFamily_ae (continuous_spacePhase y) 1 v] with ξ h1
  have h0 : ((1 * spacePhase y ξ : ℝ) : ℂ) = ((2 * π * -⟪ξ, y⟫_ℝ : ℝ) : ℂ) := by
    rw [one_mul, spacePhase, mul_neg]
  rw [h1, h0, inner_smul_right, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]

end PhysicsMath.QuantumFieldTheory.DiracField
