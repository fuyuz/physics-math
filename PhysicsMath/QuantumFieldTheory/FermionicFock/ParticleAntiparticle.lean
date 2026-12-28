module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import PhysicsMath.Mathematics.Antiunitary
public import PhysicsMath.QuantumFieldTheory.FermionicFock.Energy

/-!
# Particles and antiparticles

A field equation such as Dirac's has solutions of both signs of the energy. Let `L` be its space
of solutions, `P` the orthogonal projection onto those of positive energy, and `κ` an antiunitary
map. Fermions are then not put into the states of `L`, but into the states of

`L₊ ⊕ L₋`, `L₊ = ran P`, `L₋ = κ ran (1 - P)`:

particles and antiparticles. The field is `Ψ(f) = a(P f, 0) + a(0, κ (1 - P) f)†`. It satisfies
the same anticommutation relations as `a(f)` over `L`, but its energy is nonnegative. No states
of negative energy are filled beforehand: this is Dirac's sea without a sea.

## Physical assumptions
- The quantization itself: the single-particle space `L₊ ⊕ L₋` and the form of `Ψ` are the
  definition of the quantized field, not derived from a more basic principle.

## Main definitions
- `ParticleSpace κ M`: `M ⊕ κ Mᗮ`, where `M = ran P`
- `particlePart`, `antiPart`: `(P f, 0)` and `(0, κ (1 - P) f)`
- `field κ M f`: `Ψ(f)`
- `singleGroup κ V`: the evolution of particles and antiparticles

## Main results
- `isCAR_field`: `{Ψ(f), Ψ(g)} = 0`, `{Ψ(f), Ψ(g)†} = ⟪f, g⟫`; hence `‖Ψ(f)‖ = ‖f‖`
- `secondQuant_field`: covariance `Γ Ψ(f) Γ⁻¹ = Ψ(V f)`
- `isNonnegativeFrequency_secondQuant_singleGroup`: **the energy is nonnegative**
- `secondQuant_charge_field`, `secondQuant_charge_kerState`: **charge**: `Ψ(f)` lowers the number
  of particles minus the number of antiparticles by one

Without the projection, that is with the field `a(f)` itself, the energy is not bounded below if
there are infinitely many states of negative energy (`exists_energy_le_secondQuant`).

## Not covered
The charge and the energy as unbounded self-adjoint operators; the coupling to an external field;
implementability of transformations that do not commute with `P`.

## References
- P. A. M. Dirac, *A theory of electrons and protons*, Proc. R. Soc. Lond. A **126**, 360 (1930)
-/

@[expose] public section

open Submodule PhysicsMath.Mathematics
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.QuantumFieldTheory.FermionicFock

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  (κ : L ≃ₗᵢ⋆[ℂ] L) (M : Submodule ℂ L) [M.HasOrthogonalProjection]

/-- The space `κ Mᗮ` of the states of one antiparticle. -/
noncomputable def antiSpace : Submodule ℂ L := Mᗮ.map κ.toLinearEquiv.toLinearMap

/-- The states of one particle or antiparticle: `M ⊕ κ Mᗮ`. -/
abbrev ParticleSpace := WithLp 2 (M × antiSpace κ M)

/-- `f ↦ (P f, 0)`. -/
noncomputable def particlePart : L →ₗ[ℂ] ParticleSpace κ M :=
  (WithLp.linearEquiv 2 ℂ (M × antiSpace κ M)).symm.toLinearMap
    ∘ₗ LinearMap.inl ℂ M (antiSpace κ M) ∘ₗ M.orthogonalProjectionOnto.toLinearMap

/-- `κ (1 - P) f` as an element of `κ Mᗮ`. -/
noncomputable def antiComponent : L →ₗ⋆[ℂ] antiSpace κ M where
  toFun f := ⟨κ (Mᗮ.starProjection f), mem_map_of_mem (Mᗮ.starProjection_apply_mem f)⟩
  map_add' f g := by
    refine Subtype.ext ?_
    simp [map_add]
  map_smul' c f := by
    refine Subtype.ext ?_
    simp [map_smul, LinearIsometryEquiv.map_smulₛₗ]

/-- `f ↦ (0, κ (1 - P) f)`, conjugate-linear. -/
noncomputable def antiPart : L →ₗ⋆[ℂ] ParticleSpace κ M :=
  (WithLp.linearEquiv 2 ℂ (M × antiSpace κ M)).symm.toLinearMap
    ∘ₛₗ LinearMap.inr ℂ M (antiSpace κ M) ∘ₛₗ antiComponent κ M

theorem inner_particlePart (f g : L) :
    ⟪particlePart κ M f, particlePart κ M g⟫_ℂ = ⟪f, M.starProjection g⟫_ℂ := by
  change ⟪M.orthogonalProjectionOnto f, M.orthogonalProjectionOnto g⟫_ℂ
    + ⟪(0 : antiSpace κ M), 0⟫_ℂ = _
  rw [inner_zero_left, add_zero, Submodule.coe_inner,
    ← M.starProjection_apply, ← M.starProjection_apply,
    M.inner_starProjection_left_eq_right,
    M.starProjection_eq_self_iff.2 (M.starProjection_apply_mem g)]

theorem inner_antiPart (f g : L) :
    ⟪antiPart κ M f, antiPart κ M g⟫_ℂ = ⟪g, Mᗮ.starProjection f⟫_ℂ := by
  change ⟪(0 : M), 0⟫_ℂ
    + ⟪κ (Mᗮ.starProjection f), κ (Mᗮ.starProjection g)⟫_ℂ = _
  rw [inner_zero_left, zero_add, inner_antiunitary, Mᗮ.inner_starProjection_left_eq_right,
    Mᗮ.starProjection_eq_self_iff.2 (Mᗮ.starProjection_apply_mem f)]

theorem inner_particlePart_antiPart (f g : L) :
    ⟪particlePart κ M f, antiPart κ M g⟫_ℂ = 0 := by
  change ⟪M.orthogonalProjectionOnto f, 0⟫_ℂ + ⟪0, antiComponent κ M g⟫_ℂ = 0
  rw [inner_zero_left, inner_zero_right, add_zero]

theorem inner_antiPart_particlePart (f g : L) :
    ⟪antiPart κ M f, particlePart κ M g⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_particlePart_antiPart, map_zero]

/-- The **field** `Ψ(f) = a(P f, 0) + a(0, κ (1 - P) f)†`: it removes a particle or creates an
antiparticle. -/
noncomputable def field (f : L) :
    FermionFock (ParticleSpace κ M) →L[ℂ] FermionFock (ParticleSpace κ M) :=
  annihilate (particlePart κ M f) + star (annihilate (antiPart κ M f))

/-- **The field satisfies the canonical anticommutation relations** over `L`. -/
theorem isCAR_field : IsCAR (field κ M) := by
  have h := isCAR_annihilate (L := ParticleSpace κ M)
  refine ⟨fun f g => ?_, fun c f => ?_, fun f g => ?_, fun f g => ?_⟩
  · simp only [field, map_add, h.map_add, star_add]
    abel
  · simp only [field, map_smul, LinearMap.map_smulₛₗ, h.map_smul, star_smul,
      ← starRingEnd_apply, Complex.conj_conj, smul_add]
  · have h1 := h.anticomm (particlePart κ M f) (particlePart κ M g)
    have h2 := h.anticomm_star_star (antiPart κ M f) (antiPart κ M g)
    have h3 := h.anticomm_star (particlePart κ M f) (antiPart κ M g)
    have h4 := h.anticomm_star (particlePart κ M g) (antiPart κ M f)
    rw [inner_particlePart_antiPart, zero_smul] at h3 h4
    simp only [field, add_mul, mul_add]
    linear_combination (norm := abel) h1 + h2 + h3 + h4
  · have h1 := h.anticomm_star (particlePart κ M f) (particlePart κ M g)
    have h2 := h.anticomm_star (antiPart κ M g) (antiPart κ M f)
    have h3 := h.anticomm (particlePart κ M f) (antiPart κ M g)
    have h4 := h.anticomm_star_star (antiPart κ M f) (particlePart κ M g)
    have h5 : ⟪f, g⟫_ℂ = ⟪particlePart κ M f, particlePart κ M g⟫_ℂ
        + ⟪antiPart κ M g, antiPart κ M f⟫_ℂ := by
      rw [inner_particlePart, inner_antiPart, ← inner_add_right,
        M.starProjection_add_starProjection_orthogonal]
    rw [h5, add_smul]
    simp only [field, star_add, star_star, add_mul, mul_add]
    linear_combination (norm := abel) h1 + h2 + h3 + h4

/-- `‖Ψ(f)‖ = ‖f‖`. -/
theorem norm_field (f : L) : ‖field κ M f‖ = ‖f‖ := (isCAR_field κ M).norm_eq f

/-! ### Evolution -/

variable {M}

/-- A unitary operator that commutes with `P` maps `ran P` onto itself, and also `ran (1 - P)`. -/
theorem map_eq_of_commute {W : L ≃ₗᵢ[ℂ] L}
    (hW : ∀ f, W (M.starProjection f) = M.starProjection (W f)) :
    M.map W.toLinearEquiv.toLinearMap = M ∧ Mᗮ.map W.toLinearEquiv.toLinearMap = Mᗮ := by
  have hs : ∀ f, W.symm (M.starProjection f) = M.starProjection (W.symm f) := by
    intro f
    apply W.injective
    rw [hW, W.apply_symm_apply, W.apply_symm_apply]
  have h1 : ∀ (V : L ≃ₗᵢ[ℂ] L), (∀ f, V (M.starProjection f) = M.starProjection (V f)) →
      ∀ x ∈ M, V x ∈ M := by
    intro V hV x hx
    have := hV x
    rw [M.starProjection_eq_self_iff.2 hx] at this
    exact M.starProjection_eq_self_iff.1 this.symm
  have h2 : ∀ (V : L ≃ₗᵢ[ℂ] L), (∀ x ∈ M, V.symm x ∈ M) → ∀ x ∈ Mᗮ, V x ∈ Mᗮ := by
    intro V hV x hx
    rw [mem_orthogonal]
    intro y hy
    rw [← V.apply_symm_apply y, V.inner_map_map]
    exact inner_right_of_mem_orthogonal (hV y hy) hx
  constructor
  · refine le_antisymm (map_le_iff_le_comap.2 fun x hx => h1 W hW x hx) fun x hx => ?_
    exact ⟨W.symm x, h1 _ hs x hx, W.apply_symm_apply x⟩
  · refine le_antisymm (map_le_iff_le_comap.2 fun x hx => h2 W (h1 _ hs) x hx) fun x hx => ?_
    exact ⟨W.symm x, h2 W.symm (h1 W hW) x hx, W.apply_symm_apply x⟩

/-- The action of a unitary operator `W` of `L` that commutes with `P` on particles (by `W`) and
antiparticles (by `κ W κ⁻¹`). -/
noncomputable def singleEquiv (W : L ≃ₗᵢ[ℂ] L)
    (hW : ∀ f, W (M.starProjection f) = M.starProjection (W f)) :
    ParticleSpace κ M ≃ₗᵢ[ℂ] ParticleSpace κ M :=
  have h : (antiSpace κ M).map ((κ.symm.trans W).trans κ).toLinearEquiv.toLinearMap
      = antiSpace κ M := by
    refine SetLike.coe_injective ?_
    have h2 := congrArg (fun p : Submodule ℂ L => (p : Set L)) (map_eq_of_commute hW).2
    simp only [map_coe, antiSpace] at h2 ⊢
    rw [Set.image_image]
    conv_rhs => rw [← h2, Set.image_image]
    exact Set.image_congr fun x _ => by simp
  LinearIsometryEquiv.withLpProdCongr 2
    ((W.submoduleMap M).trans (LinearIsometryEquiv.ofEq _ _ (map_eq_of_commute hW).1))
    ((((κ.symm.trans W).trans κ).submoduleMap (antiSpace κ M)).trans
      (LinearIsometryEquiv.ofEq _ _ h))

theorem singleEquiv_particlePart (W : L ≃ₗᵢ[ℂ] L)
    (hW : ∀ f, W (M.starProjection f) = M.starProjection (W f)) (f : L) :
    singleEquiv κ W hW (particlePart κ M f) = particlePart κ M (W f) := by
  refine WithLp.ofLp_injective 2 (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · exact hW f
  · change κ (W (κ.symm 0)) = 0
    simp

theorem singleEquiv_antiPart (W : L ≃ₗᵢ[ℂ] L)
    (hW : ∀ f, W (M.starProjection f) = M.starProjection (W f)) (f : L) :
    singleEquiv κ W hW (antiPart κ M f) = antiPart κ M (W f) := by
  refine WithLp.ofLp_injective 2 (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · change W 0 = 0
    exact map_zero W
  · change κ (W (κ.symm (κ (Mᗮ.starProjection f)))) = κ (Mᗮ.starProjection (W f))
    rw [κ.symm_apply_apply, M.starProjection_orthogonal_val, M.starProjection_orthogonal_val,
      map_sub, hW]

/-- **Covariance**: `Γ Ψ(f) = Ψ(W f) Γ`. -/
theorem secondQuant_field (W : L ≃ₗᵢ[ℂ] L)
    (hW : ∀ f, W (M.starProjection f) = M.starProjection (W f)) (f : L)
    (ψ : FermionFock (ParticleSpace κ M)) :
    secondQuant (singleEquiv κ W hW) (field κ M f ψ)
      = field κ M (W f) (secondQuant (singleEquiv κ W hW) ψ) := by
  simp only [field, _root_.add_apply, map_add, star_annihilate, secondQuant_annihilate,
    secondQuant_create, singleEquiv_particlePart, singleEquiv_antiPart]

theorem singleEquiv_mul (W W' : L ≃ₗᵢ[ℂ] L)
    (hW : ∀ f, W (M.starProjection f) = M.starProjection (W f))
    (hW' : ∀ f, W' (M.starProjection f) = M.starProjection (W' f))
    (h : ∀ f, (W * W') (M.starProjection f) = M.starProjection ((W * W') f)) :
    singleEquiv κ (W * W') h = singleEquiv κ W hW * singleEquiv κ W' hW' := by
  refine LinearIsometryEquiv.ext fun ψ => ?_
  refine WithLp.ofLp_injective 2 (Prod.ext (Subtype.ext rfl) (Subtype.ext ?_))
  change κ ((W * W') (κ.symm _)) = κ (W (κ.symm (κ (W' (κ.symm _)))))
  rw [κ.symm_apply_apply]
  rfl

/-- Strongly continuous families act strongly continuously on particles and antiparticles. -/
theorem continuous_singleEquiv {T : Type*} [TopologicalSpace T] (W : T → L ≃ₗᵢ[ℂ] L)
    (hW : ∀ t f, W t (M.starProjection f) = M.starProjection (W t f))
    (hc : ∀ f, Continuous fun t => W t f) (ψ : ParticleSpace κ M) :
    Continuous fun t => singleEquiv κ (W t) (hW t) ψ := by
  refine (WithLp.prod_continuous_toLp 2 _ _).comp
    ((Continuous.subtype_mk ?_ _).prodMk (Continuous.subtype_mk ?_ _))
  · exact hc _
  · exact κ.continuous.comp (hc _)

/-- If `W_t` moves all states of `L` away, it also moves all particles and antiparticles away. -/
theorem tendsto_inner_singleEquiv {T : Type*} {l : Filter T} (W : T → L ≃ₗᵢ[ℂ] L)
    (hW : ∀ t f, W t (M.starProjection f) = M.starProjection (W t f))
    (h : ∀ f g, Filter.Tendsto (fun t => ⟪f, W t g⟫_ℂ) l (nhds 0))
    (ψ χ : ParticleSpace κ M) :
    Filter.Tendsto (fun t => ⟪ψ, singleEquiv κ (W t) (hW t) χ⟫_ℂ) l (nhds 0) := by
  have h2 := (Complex.continuous_conj.tendsto 0).comp
    (h (κ.symm ψ.ofLp.2) (κ.symm χ.ofLp.2))
  have h3 := (h ψ.ofLp.1 χ.ofLp.1).add h2
  rw [map_zero, add_zero] at h3
  refine h3.congr fun t => ?_
  change _ = ⟪(ψ.ofLp.1 : L), W t χ.ofLp.1⟫_ℂ
    + ⟪(ψ.ofLp.2 : L), κ (W t (κ.symm χ.ofLp.2))⟫_ℂ
  have h4 : ⟪(ψ.ofLp.2 : L), κ (W t (κ.symm χ.ofLp.2))⟫_ℂ
      = conj ⟪κ.symm ψ.ofLp.2, W t (κ.symm χ.ofLp.2)⟫_ℂ := by
    conv_lhs => rw [← κ.apply_symm_apply (ψ.ofLp.2 : L), inner_antiunitary]
    rw [inner_conj_symm]
  rw [h4]
  rfl

/-- The evolution of particles and antiparticles given by a unitary group of `L` that commutes
with `P`. -/
noncomputable def singleGroup (V : UnitaryGroup L)
    (hV : ∀ t f, V.U t (M.starProjection f) = M.starProjection (V.U t f)) :
    UnitaryGroup (ParticleSpace κ M) where
  U t := singleEquiv κ (V.U t) (hV t)
  add_apply s t ψ := by
    refine WithLp.ofLp_injective 2 (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · exact V.add_apply s t _
    · change κ (V.U (s + t) (κ.symm _)) = κ (V.U s (κ.symm (κ (V.U t (κ.symm _)))))
      rw [κ.symm_apply_apply, V.add_apply]
  continuous_apply ψ := continuous_singleEquiv κ V.U hV V.continuous_apply ψ

/-- **The energy is nonnegative**: if `V` has nonnegative frequencies on `ran P` and nonpositive
ones on `ran (1 - P)`, then every state of particles and antiparticles has nonnegative
energies. -/
theorem isNonnegativeFrequency_secondQuant_singleGroup (V : UnitaryGroup L)
    (hV : ∀ t f, V.U t (M.starProjection f) = M.starProjection (V.U t f))
    (hpos : ∀ f ∈ M, IsNonnegativeFrequency fun t => ⟪f, V.U t f⟫_ℂ)
    (hneg : ∀ f ∈ Mᗮ, IsNonnegativeFrequency fun t => ⟪f, V.U (-t) f⟫_ℂ)
    (ψ : FermionFock (ParticleSpace κ M)) :
    IsNonnegativeFrequency fun t => ⟪ψ, secondQuant ((singleGroup κ V hV).U t) ψ⟫_ℂ := by
  refine isNonnegativeFrequency_secondQuant (singleGroup κ V hV) (fun h => ?_) ψ
  obtain ⟨g, hg, hgv⟩ := mem_map.1 h.ofLp.2.2
  have e : (fun t => ⟪h, (singleGroup κ V hV).U t h⟫_ℂ)
      = (fun t => ⟪(h.ofLp.1 : L), V.U t h.ofLp.1⟫_ℂ) + fun t => ⟪g, V.U (-t) g⟫_ℂ := by
    funext t
    change ⟪(h.ofLp.1 : L), V.U t h.ofLp.1⟫_ℂ
      + ⟪(h.ofLp.2 : L), κ (V.U t (κ.symm h.ofLp.2))⟫_ℂ = _
    have hg' : κ g = (h.ofLp.2 : L) := hgv
    have h1 : V.U t (V.U (-t) g) = g := by
      rw [← V.add_apply, add_neg_cancel, V.zero_apply]
    rw [Pi.add_apply, ← hg', κ.symm_apply_apply, inner_antiunitary,
      ← (V.U (-t)).inner_map_map (V.U t g), ← V.add_apply, neg_add_cancel, V.zero_apply]
  rw [e]
  exact (hpos _ h.ofLp.1.2).add (hneg g hg)

/-! ### Charge -/

/-- Multiplication by the phase `e^{iθ}`. -/
noncomputable def phaseEquivL (θ : ℝ) : L ≃ₗᵢ[ℂ] L where
  toLinearEquiv := LinearEquiv.smulOfUnit
    (Units.mk0 (Complex.exp ((θ : ℂ) * Complex.I)) (Complex.exp_ne_zero _))
  norm_map' f := by
    change ‖Complex.exp ((θ : ℂ) * Complex.I) • f‖ = ‖f‖
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem phaseEquivL_apply (θ : ℝ) (f : L) :
    phaseEquivL θ f = Complex.exp ((θ : ℂ) * Complex.I) • f := rfl

theorem phaseEquivL_commute (θ : ℝ) (f : L) :
    phaseEquivL θ (M.starProjection f) = M.starProjection (phaseEquivL θ f) := by
  rw [phaseEquivL_apply, phaseEquivL_apply, map_smul]

/-- The action `e^{iθQ}` of the charge `Q` on the states. -/
noncomputable def chargeEquiv (M : Submodule ℂ L) [M.HasOrthogonalProjection] (θ : ℝ) :
    FermionFock (ParticleSpace κ M) ≃ₗᵢ[ℂ] FermionFock (ParticleSpace κ M) :=
  secondQuant (singleEquiv κ (phaseEquivL θ) (phaseEquivL_commute θ))

/-- **The field carries the charge `-1`**: `e^{iθQ} Ψ(f) = e^{-iθ} Ψ(f) e^{iθQ}`. -/
theorem secondQuant_charge_field (θ : ℝ) (f : L) (ψ : FermionFock (ParticleSpace κ M)) :
    chargeEquiv κ M θ (field κ M f ψ)
      = Complex.exp (-((θ : ℂ) * Complex.I)) • field κ M f (chargeEquiv κ M θ ψ) := by
  rw [chargeEquiv, secondQuant_field, phaseEquivL_apply, (isCAR_field κ M).map_smul,
    _root_.smul_apply, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

/-- **Charge of the states**: a state of `n` particles and `k` antiparticles has the charge
`n - k`. -/
theorem secondQuant_charge_kerState (θ : ℝ) {n k : ℕ} (F : Fin n → L) (G : Fin k → L) :
    chargeEquiv κ M θ
        (kerState ⟨n + k, Fin.append (particlePart κ M ∘ F) (antiPart κ M ∘ G)⟩)
      = Complex.exp (((θ * ((n : ℝ) - k) : ℝ) : ℂ) * Complex.I)
        • kerState ⟨n + k, Fin.append (particlePart κ M ∘ F) (antiPart κ M ∘ G)⟩ := by
  set c : Fin (n + k) → ℂ := Fin.append (fun _ => Complex.exp ((θ : ℂ) * Complex.I))
    (fun _ => Complex.exp (-((θ : ℂ) * Complex.I))) with hc
  set H := Fin.append (particlePart κ M ∘ F) (antiPart κ M ∘ G) with hH
  have h1 : Config.map (singleEquiv κ (phaseEquivL θ) (phaseEquivL_commute θ))
      ⟨n + k, H⟩ = ⟨n + k, fun i => c i • H i⟩ := by
    refine congrArg (Sigma.mk _) (funext fun i => ?_)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Function.comp, hc, hH, Fin.append_left, singleEquiv_particlePart,
        phaseEquivL_apply, map_smul]
    · simp only [Function.comp, hc, hH, Fin.append_right, singleEquiv_antiPart,
        phaseEquivL_apply, LinearMap.map_smulₛₗ, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have h2 : ∏ i, c i = Complex.exp (((θ * ((n : ℝ) - k) : ℝ) : ℂ) * Complex.I) := by
    rw [Fin.prod_univ_add]
    simp only [hc, Fin.append_left, Fin.append_right, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [chargeEquiv, secondQuant_kerState, h1, kerState_smul, h2]

end PhysicsMath.QuantumFieldTheory.FermionicFock
