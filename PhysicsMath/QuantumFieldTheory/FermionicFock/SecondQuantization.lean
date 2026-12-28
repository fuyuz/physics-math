module

public import PhysicsMath.QuantumFieldTheory.FermionicFock.Space

/-!
# Second quantization for fermions

A unitary operator `V` of the single-particle space gives a unitary operator `Γ(V)` of fermionic
Fock space, which moves every particle by `V`: `Γ(V) a(f) Γ(V)⁻¹ = a(V f)` and `Γ(V) Ω = Ω`.

## Physical assumptions
- None.

## Main definitions
- `secondQuant`: `V ↦ Γ(V)`, a homomorphism of groups

## Main results
- `secondQuant_annihilate`, `secondQuant_create`: covariance of the operators
- `continuous_secondQuant`: strong continuity
- `eq_smul_fockVacuum_of_invariant`: the vacuum is the only invariant state of a group that moves
  all single-particle states away
-/

@[expose] public section

open ContinuousLinearMap Submodule Set Filter Matrix PhysicsMath.Mathematics
open scoped InnerProductSpace ComplexConjugate Topology

namespace PhysicsMath.QuantumFieldTheory.FermionicFock

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- The list of the states `V fᵢ`. -/
def Config.map (V : L → L) (x : Config L) : Config L := ⟨x.1, V ∘ x.2⟩

omit [NormedAddCommGroup L] [InnerProductSpace ℂ L] in
theorem Config.map_cons (V : L → L) (f : L) (x : Config L) :
    (x.cons f).map V = (x.map V).cons (V f) := by
  simp only [Config.map, Config.cons]
  exact congrArg (Sigma.mk _) (Fin.comp_cons V f x.2)

theorem slater_map (V : L ≃ₗᵢ[ℂ] L) (x y : Config L) :
    slater (x.map V) (y.map V) = slater x y := by
  obtain ⟨n, F⟩ := x
  obtain ⟨m, G⟩ := y
  rcases eq_or_ne n m with rfl | h
  · simp only [Config.map, slater_mk, Function.comp, V.inner_map_map]
  · rw [slater_of_ne (x := ⟨n, F⟩) h]
    exact slater_of_ne h

theorem dense_span_kerState_map (V : L ≃ₗᵢ[ℂ] L) :
    Dense (span ℂ (range fun x : Config L => kerState (x.map V)) : Set (FermionFock L)) := by
  have h : Function.Surjective (Config.map (V : L → L)) := by
    rintro ⟨n, F⟩
    refine ⟨⟨n, V.symm ∘ F⟩, ?_⟩
    simp [Config.map, Function.comp_def]
  rw [show (range fun x : Config L => kerState (x.map V)) = range (kerState (L := L)) from
    h.range_comp kerState]
  exact dense_span_kerState L

/-- The second quantization of one unitary operator. -/
noncomputable def secondQuantEquiv (V : L ≃ₗᵢ[ℂ] L) : FermionFock L ≃ₗᵢ[ℂ] FermionFock L :=
  unitaryOfInnerEq (dense_span_kerState L) (dense_span_kerState_map V)
    (fun x y => by rw [inner_kerState, inner_kerState, slater_map])

theorem secondQuantEquiv_kerState (V : L ≃ₗᵢ[ℂ] L) (x : Config L) :
    secondQuantEquiv V (kerState x) = kerState (x.map V) :=
  unitaryOfInnerEq_apply _ _ _ x

/-- Two bounded operators that agree on the states of all lists are equal. -/
theorem ext_kerState_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A B : FermionFock L →L[ℂ] F} (h : ∀ x, A (kerState x) = B (kerState x)) (ψ : FermionFock L) :
    A ψ = B ψ :=
  DFunLike.congr_fun (ContinuousLinearMap.ext_on (dense_span_kerState L) (f := A) (g := B) (by
    rintro _ ⟨x, rfl⟩
    exact h x)) ψ

/-- **Second quantization** `V ↦ Γ(V)`, a unitary representation on fermionic Fock space of the
group of unitary operators of the single-particle space. -/
noncomputable def secondQuant : (L ≃ₗᵢ[ℂ] L) →* (FermionFock L ≃ₗᵢ[ℂ] FermionFock L) :=
  .mk' secondQuantEquiv fun U V => LinearIsometryEquiv.ext fun ψ =>
    ext_kerState_apply
      (A := (secondQuantEquiv (U * V)).toLinearIsometry.toContinuousLinearMap)
      (B := (secondQuantEquiv U * secondQuantEquiv V).toLinearIsometry.toContinuousLinearMap)
      (fun x => by
        change secondQuantEquiv (U * V) (kerState x)
          = secondQuantEquiv U (secondQuantEquiv V (kerState x))
        rw [secondQuantEquiv_kerState, secondQuantEquiv_kerState, secondQuantEquiv_kerState]
        rfl) ψ

/-- `Γ(V)` moves every particle by `V`. -/
@[simp]
theorem secondQuant_kerState (V : L ≃ₗᵢ[ℂ] L) (x : Config L) :
    secondQuant V (kerState x) = kerState (x.map V) :=
  secondQuantEquiv_kerState V x

/-- `Γ(V) Ω = Ω`. -/
@[simp]
theorem secondQuant_fockVacuum (V : L ≃ₗᵢ[ℂ] L) :
    secondQuant V (fockVacuum L) = fockVacuum L := by
  rw [fockVacuum, secondQuant_kerState]
  exact kerState_zero _

/-- `Γ(V) a(f)† = a(V f)† Γ(V)`. -/
theorem secondQuant_create (V : L ≃ₗᵢ[ℂ] L) (f : L) (ψ : FermionFock L) :
    secondQuant V (create f ψ) = create (V f) (secondQuant V ψ) := by
  refine ext_kerState_apply
    (A := (secondQuant V).toLinearIsometry.toContinuousLinearMap ∘L create f)
    (B := create (V f) ∘L (secondQuant V).toLinearIsometry.toContinuousLinearMap) (fun x => ?_) ψ
  change secondQuant V (create f (kerState x)) = create (V f) (secondQuant V (kerState x))
  rw [create_kerState, secondQuant_kerState, secondQuant_kerState, create_kerState,
    Config.map_cons]

/-- `Γ(V) a(f) = a(V f) Γ(V)`. -/
theorem secondQuant_annihilate (V : L ≃ₗᵢ[ℂ] L) (f : L) (ψ : FermionFock L) :
    secondQuant V (annihilate f ψ) = annihilate (V f) (secondQuant V ψ) := by
  refine ext_inner_left ℂ fun χ => ?_
  obtain ⟨φ, rfl⟩ := (secondQuant V).surjective χ
  rw [(secondQuant V).inner_map_map, annihilate, annihilate, star_eq_adjoint, star_eq_adjoint,
    adjoint_inner_right, adjoint_inner_right, ← secondQuant_create,
    (secondQuant V).inner_map_map]

/-- `f ↦ a(f)†` is continuous. -/
theorem continuous_create : Continuous (create (L := L)) := by
  have h : Continuous fun f : L => star (annihilate f) :=
    continuous_star.comp isCAR_annihilate.continuous
  simpa only [star_annihilate] using h

/-- If `V` is strongly continuous, then so is `Γ(V)`. -/
theorem continuous_secondQuant {T : Type*} [TopologicalSpace T] {V : T → L ≃ₗᵢ[ℂ] L}
    (hV : ∀ f, Continuous fun t => V t f) (ψ : FermionFock L) :
    Continuous fun t => secondQuant (V t) ψ := by
  refine continuous_apply_of_dense_span
    (A := fun t => (secondQuant (V t)).toLinearIsometry.toContinuousLinearMap)
    (fun t => (secondQuant (V t)).toLinearIsometry.norm_toContinuousLinearMap_le)
    (dense_span_kerState L) ?_ ψ
  rintro _ ⟨⟨n, F⟩, rfl⟩
  change Continuous fun t => secondQuant (V t) (kerState ⟨n, F⟩)
  induction n with
  | zero => simp only [kerState_zero, secondQuant_fockVacuum, continuous_const]
  | succ n ih =>
    have h : kerState ⟨n + 1, F⟩ = create (F 0) (kerState ⟨n, Fin.tail F⟩) := by
      rw [create_kerState, Config.cons]
      exact congrArg (fun G => kerState ⟨n + 1, G⟩) (Fin.cons_self_tail F).symm
    simp only [h, secondQuant_create]
    exact (continuous_create.comp (hV (F 0))).clm_apply (ih (Fin.tail F))

/-! ### Uniqueness of the vacuum -/

variable {T : Type*} {l : Filter T} {U : T → L ≃ₗᵢ[ℂ] L}

/-- **Factorization of correlations**: if `⟪f, U_t g⟫ → 0` for all `f`, `g`, then
`⟪ψ, Γ(U_t) χ⟫ → ⟪ψ, Ω⟫ ⟪Ω, χ⟫`. -/
theorem tendsto_inner_secondQuant (hU : ∀ f g, Tendsto (fun t => ⟪f, U t g⟫_ℂ) l (𝓝 0))
    (ψ χ : FermionFock L) :
    Tendsto (fun t => ⟪ψ, secondQuant (U t) χ⟫_ℂ) l
      (𝓝 (⟪ψ, fockVacuum L⟫_ℂ * ⟪fockVacuum L, χ⟫_ℂ)) := by
  set A : T → FermionFock L →L[ℂ] FermionFock L := fun t =>
    (secondQuant (U t)).toLinearIsometry.toContinuousLinearMap with hA
  have hAn : ∀ t, ‖A t‖ ≤ 1 := fun t =>
    (secondQuant (U t)).toLinearIsometry.norm_toContinuousLinearMap_le
  -- the limit on two states of lists
  have hk : ∀ x y : Config L, Tendsto (fun t => ⟪kerState x, secondQuant (U t) (kerState y)⟫_ℂ) l
      (𝓝 (⟪kerState x, fockVacuum L⟫_ℂ * ⟪fockVacuum L, kerState y⟫_ℂ)) := by
    rintro ⟨n, F⟩ ⟨m, G⟩
    cases m with
    | zero =>
      simp only [kerState_zero, secondQuant_fockVacuum]
      rw [inner_self_eq_norm_sq_to_K (fockVacuum L), norm_fockVacuum]
      simp [tendsto_const_nhds]
    | succ m =>
      have h0 : ⟪fockVacuum L, kerState ⟨m + 1, G⟩⟫_ℂ = 0 := by
        rw [fockVacuum, inner_kerState, slater_of_ne (by simp)]
      simp only [h0, mul_zero, secondQuant_kerState, inner_kerState, Config.map]
      rcases eq_or_ne n (m + 1) with rfl | h
      · simp only [slater_mk, Function.comp]
        have hm : Tendsto (fun t => of fun i j => ⟪F i, U t (G j)⟫_ℂ) l (𝓝 0) :=
          tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hU (F i) (G j)
        have := ((continuous_id.matrix_det (R := ℂ) (n := Fin (m + 1))).tendsto 0).comp hm
        rwa [id, Matrix.det_zero] at this
      · simp only [slater_of_ne (x := ⟨n, F⟩) (y := ⟨m + 1, U _ ∘ G⟩) h, tendsto_const_nhds]
  have h1 : ∀ y : Config L, ∀ ψ : FermionFock L,
      Tendsto (fun t => ⟪ψ, secondQuant (U t) (kerState y)⟫_ℂ) l
        (𝓝 (⟪ψ, fockVacuum L⟫_ℂ * ⟪fockVacuum L, kerState y⟫_ℂ)) := by
    intro y ψ
    have h : Tendsto (fun t => innerSL ℂ (A t (kerState y)) ψ) l
        (𝓝 ((conj ⟪fockVacuum L, kerState y⟫_ℂ • innerSL ℂ (fockVacuum L)) ψ)) := by
      refine tendsto_apply_of_dense_span (C := ‖kerState y‖) (fun t => ?_)
        (dense_span_kerState L) ?_ ψ
      · rw [innerSL_apply_norm]
        exact ((secondQuant (U t)).norm_map _).le
      · rintro _ ⟨x, rfl⟩
        have h2 := (Complex.continuous_conj.tendsto _).comp (hk x y)
        simp only [Function.comp_def, map_mul, inner_conj_symm] at h2
        rw [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul, inner_conj_symm, mul_comm]
        exact h2
    have h' := (Complex.continuous_conj.tendsto _).comp h
    simp only [Function.comp_def, _root_.smul_apply, innerSL_apply_apply, smul_eq_mul, map_mul,
      inner_conj_symm] at h'
    rw [mul_comm]
    exact h'
  have h : Tendsto (fun t => (innerSL ℂ ψ ∘L A t) χ) l
      (𝓝 ((⟪ψ, fockVacuum L⟫_ℂ • innerSL ℂ (fockVacuum L)) χ)) := by
    refine tendsto_apply_of_dense_span (C := ‖ψ‖ * 1) (fun t => ?_) (dense_span_kerState L) ?_ χ
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [innerSL_apply_norm]
      exact mul_le_mul_of_nonneg_left (hAn t) (norm_nonneg _)
    · rintro _ ⟨y, rfl⟩
      exact h1 y ψ
  exact h

/-- **The vacuum is the only invariant state**: if `⟪f, U_t g⟫ → 0` for all `f`, `g`, then a
vector that is invariant under all `Γ(U_t)` is a multiple of the vacuum. -/
theorem eq_smul_fockVacuum_of_invariant [l.NeBot]
    (hU : ∀ f g, Tendsto (fun t => ⟪f, U t g⟫_ℂ) l (𝓝 0)) {ψ : FermionFock L}
    (hψ : ∀ t, secondQuant (U t) ψ = ψ) : ψ = ⟪fockVacuum L, ψ⟫_ℂ • fockVacuum L := by
  refine ext_inner_left ℂ fun χ => ?_
  have h := tendsto_inner_secondQuant hU χ ψ
  simp only [hψ] at h
  rw [tendsto_nhds_unique tendsto_const_nhds h, inner_smul_right, mul_comm]

end PhysicsMath.QuantumFieldTheory.FermionicFock
