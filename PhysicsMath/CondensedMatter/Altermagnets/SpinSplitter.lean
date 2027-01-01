module

public import PhysicsMath.CondensedMatter.ElectronTransport.LinearResponse
public import PhysicsMath.CondensedMatter.Altermagnets.SquareLattice

/-!
# Spin currents in a magnet without a moment: the spin splitter

The bands of the two spins of an altermagnet are related by a symmetry `g` of the crystal,
`ε↓(k) = ε↑(g k)`. Then the currents of the two spins in the stationary solution of the
Boltzmann equation are related by `j↓(E) = g⁻¹ j↑(g E)`, to all orders in the field, and the
conductivity tensors by `σ↓ = gᵀ σ↑ g`.

* For the **mirror** in the diagonal, a field along the diagonal (the nodal direction of the
  splitting) drives a charge current along the field and a spin current exactly **perpendicular**
  to it, although there is no magnetization and no spin-orbit coupling.
* For the **rotation** by `π/2` the charge conductivity `σ↑ + σ↓` is isotropic and the spin
  conductivity `σ↑ - σ↓` is traceless, `σˢ_xx = -σˢ_yy`. The rotation alone does not make the
  spin current perpendicular to a field along the diagonal, because it allows `σˢ_xy ≠ 0`.

## Physical assumptions
Inputs that describe the model: a band for each spin, `ħk̇ = -eE`, and the Boltzmann equation with
one relaxation time, the same for both spins, which does not flip the spin
(`ElectronTransport/Boltzmann.lean`); the symmetry between the bands, as derived in
`SpinSymmetry.lean`.

## Main definitions
- `IsZoneSymmetry G g`: the integral of a periodic function over the zone is invariant under `g`
- `chargeCurrent`, `spinCurrent`: `(j↑ ± j↓)/2`, where `bandCurrent` counts two spin states

## Main results
- `bandCurrent_comp`: **`j↓(E) = g⁻¹ j↑(g E)`**
- `bandConductivity_comp`: `σ↓ = gᵀ σ↑ g`
- `isZoneSymmetry_rotQuarter`, `isZoneSymmetry_mirrorDiag`: on a square zone
- `spin_splitter`: **charge current along, spin current across** the field on the diagonal
- `conductivity_mirror`, `conductivity_rotation`: the form of the tensors

## References
- R. González-Hernández et al., *Efficient electrical spin splitter based on nonrelativistic
  collinear antiferromagnetism*, Phys. Rev. Lett. **126**, 127701 (2021)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Altermagnets

open Matrix MeasureTheory Set Real
open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.ElectronTransport

variable {d : ℕ} {G : Fin d → ℝ} {e ħ τ : ℝ} {ε : (Fin d → ℝ) → ℝ} {F : ℝ → ℝ}
  {g : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)}

/-- `g` is a **symmetry of the zone** with the periods `G`: the integral of a periodic function
over one period is invariant under `g`. -/
def IsZoneSymmetry (G : Fin d → ℝ) (g : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (Fin d → ℝ) → E),
    IsBoxPeriodic G f → ∫ k in periodBox G, f (g k) = ∫ k in periodBox G, f k

theorem IsZoneSymmetry.integral_cellMeasure {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hg : IsZoneSymmetry G g) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin d → ℝ) → E} (hf : IsBoxPeriodic G f) :
    ∫ k, f (g k) ∂cellMeasure G = ∫ k, f k ∂cellMeasure G := by
  rw [ElectronTransport.integral_cellMeasure, ElectronTransport.integral_cellMeasure, hg E f hf]

/-- The velocity in the band `ε ∘ g`, for an orthogonal `g`. -/
theorem bandVelocity_comp (orth : ∀ v i, v ⬝ᵥ g (Pi.single i 1) = g.symm v i)
    (k : Fin d → ℝ) : bandVelocity ħ (ε ∘ g) k = g.symm (bandVelocity ħ ε (g k)) := by
  funext i
  have lin : ∀ w : Fin d → ℝ, fderiv ℝ ε (g k) w / ħ = w ⬝ᵥ bandVelocity ħ ε (g k) := by
    intro w
    conv_lhs => rw [pi_eq_sum_univ' w]
    rw [map_sum, Finset.sum_div, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_div_assoc, bandVelocity]
  rw [← orth, dotProduct_comm, ← lin, bandVelocity, g.comp_right_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]

private theorem chambers_comp (a : Fin d → ℝ) (k : Fin d → ℝ) :
    chambers τ (driftFlow a) (F ∘ ε ∘ g) k = chambers τ (driftFlow (g a)) (F ∘ ε) (g k) := by
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  change _ * F (ε (g (k + (-s) • a))) = _ * F (ε (g k + (-s) • g a))
  rw [map_add, map_smul]

private theorem isBoxPeriodic_bandVelocity (hp : IsBoxPeriodic G ε) :
    IsBoxPeriodic G (bandVelocity ħ ε) := by
  intro j k
  funext i
  have h : (fun x => ε (x + Pi.single j (G j))) = ε := funext (hp j)
  simp only [bandVelocity]
  rw [← fderiv_comp_add_right, h]

private theorem isBoxPeriodic_chambers (hp : IsBoxPeriodic G ε) (a : Fin d → ℝ) :
    IsBoxPeriodic G (chambers τ (driftFlow a) (F ∘ ε)) := by
  intro j k
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  change _ * F (ε (k + Pi.single j (G j) + (-s) • a)) = _ * F (ε (k + (-s) • a))
  rw [add_right_comm, hp j]

/-- **The currents of two bands related by a symmetry** `g`: `j↓(E) = g⁻¹ j↑(g E)` for
`ε↓ = ε↑ ∘ g`, in every field. -/
theorem bandCurrent_comp (orth : ∀ v i, v ⬝ᵥ g (Pi.single i 1) = g.symm v i)
    (hg : IsZoneSymmetry G g) (hp : IsBoxPeriodic G ε) (E : Fin d → ℝ) :
    bandCurrent e ħ τ G (ε ∘ g) F E = g.symm (bandCurrent e ħ τ G ε F (g E)) := by
  set a : Fin d → ℝ := -((e / ħ) • E) with ha
  have ga : g a = -((e / ħ) • g E) := by rw [ha, map_neg, map_smul]
  set h : (Fin d → ℝ) → (Fin d → ℝ) := fun q =>
    chambers τ (driftFlow (g a)) (F ∘ ε) q • bandVelocity ħ ε q with hh
  have per : IsBoxPeriodic G h := fun j k => by
    simp only [hh]
    rw [isBoxPeriodic_chambers hp _ j, isBoxPeriodic_bandVelocity hp j]
  rw [bandCurrent, bandCurrent, currentDensity, currentDensity, map_smul, ← ha, ← ga]
  congr 1
  rw [← hg.integral_cellMeasure per, ← g.symm.integral_comp_comm]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  simp only [hh, map_smul, chambers_comp, bandVelocity_comp orth]

/-- **The conductivity tensors of two bands related by a symmetry**: `σ↓ = gᵀ σ↑ g`. -/
theorem bandConductivity_comp (orth : ∀ v i, v ⬝ᵥ g (Pi.single i 1) = g.symm v i)
    (hg : IsZoneSymmetry G g) (hp : IsBoxPeriodic G ε) (hε : ContDiff ℝ 1 ε)
    (hF : ContDiff ℝ 1 F) (i j : Fin d) :
    bandConductivity e ħ τ G (ε ∘ g) F i j
      = ∑ a, ∑ b, g (Pi.single i 1) a * g (Pi.single j 1) b
        * bandConductivity e ħ τ G ε F a b := by
  set t : Fin d → Fin d → (Fin d → ℝ) → ℝ := fun a b q =>
    2 * (bandVelocity ħ ε q a * bandVelocity ħ ε q b) * (-deriv F (ε q)) with ht
  have per : ∀ a b, IsBoxPeriodic G (t a b) := fun a b m k => by
    simp only [ht]
    rw [isBoxPeriodic_bandVelocity hp m, hp m]
  have int : ∀ a b, Integrable (fun k => t a b (g k)) (cellMeasure G) := fun a b => by
    have cv := continuous_bandVelocity (ħ := ħ) hε
    have cF := hF.continuous_deriv le_rfl
    have ce := hε.continuous
    refine integrable_cellMeasure (Continuous.comp (g := t a b) ?_ g.continuous)
    fun_prop
  have key : ∀ k, 2 * (bandVelocity ħ (ε ∘ g) k i * bandVelocity ħ (ε ∘ g) k j)
      * (-deriv F ((ε ∘ g) k))
      = ∑ a, ∑ b, g (Pi.single i 1) a * g (Pi.single j 1) b * t a b (g k) := by
    intro k
    rw [bandVelocity_comp orth, ← orth, ← orth, dotProduct, dotProduct, Finset.sum_mul_sum,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [ht, Function.comp_apply]
    ring
  simp only [bandConductivity, key]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (int a b).const_mul _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => (int a b).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, hg.integral_cellMeasure (per a b)]
  ring

/-! ### The square zone -/

/-- The rotation by `π/2` as a continuous linear equivalence. -/
noncomputable def rotQuarterL : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := rotQuarter
      invFun := fun k => ![k 1, -k 0]
      map_add' := fun x y => by
        ext j
        fin_cases j <;> simp [rotQuarter, add_comm]
      map_smul' := fun c x => by
        ext j
        fin_cases j <;> simp [rotQuarter]
      left_inv := rotQuarterEquiv.left_inv
      right_inv := rotQuarterEquiv.right_inv }

/-- The mirror in the diagonal as a continuous linear equivalence. -/
noncomputable def mirrorDiagL : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := mirrorDiag
      invFun := mirrorDiag
      map_add' := fun x y => by
        ext j
        fin_cases j <;> simp [mirrorDiag]
      map_smul' := fun c x => by
        ext j
        fin_cases j <;> simp [mirrorDiag]
      left_inv := fun k => by
        ext j
        fin_cases j <;> simp [mirrorDiag]
      right_inv := fun k => by
        ext j
        fin_cases j <;> simp [mirrorDiag] }

@[simp] theorem coe_rotQuarterL : ⇑rotQuarterL = rotQuarter := rfl

@[simp] theorem coe_mirrorDiagL : ⇑mirrorDiagL = mirrorDiag := rfl

@[simp] theorem rotQuarterL_symm_apply (k : Fin 2 → ℝ) : rotQuarterL.symm k = ![k 1, -k 0] := rfl

@[simp] theorem mirrorDiagL_symm_apply (k : Fin 2 → ℝ) : mirrorDiagL.symm k = mirrorDiag k := rfl

theorem orth_rotQuarterL (v : Fin 2 → ℝ) (i : Fin 2) :
    v ⬝ᵥ rotQuarterL (Pi.single i 1) = rotQuarterL.symm v i := by
  fin_cases i <;> simp [rotQuarter, dotProduct, Fin.sum_univ_two]

theorem orth_mirrorDiagL (v : Fin 2 → ℝ) (i : Fin 2) :
    v ⬝ᵥ mirrorDiagL (Pi.single i 1) = mirrorDiagL.symm v i := by
  fin_cases i <;> simp [mirrorDiag, dotProduct, Fin.sum_univ_two]

variable {L : ℝ}

theorem isZoneSymmetry_mirrorDiag : IsZoneSymmetry (fun _ : Fin 2 => L) mirrorDiag := by
  intro E _ _ f _
  have hm : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ)
      (Equiv.swap 0 1)) volume volume :=
    volume_measurePreserving_piCongrLeft _ _
  have e : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) (Equiv.swap 0 1))
      = mirrorDiag := by
    funext k j
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    fin_cases j <;> simp [mirrorDiag]
  have box : mirrorDiag ⁻¹' periodBox (fun _ : Fin 2 => L) = periodBox (fun _ : Fin 2 => L) := by
    ext k
    simp [periodBox, mirrorDiag, Fin.forall_fin_two, and_comm]
  have h := hm.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) f
    (periodBox fun _ : Fin 2 => L)
  rwa [e, box] at h

theorem isZoneSymmetry_rotQuarter : IsZoneSymmetry (fun _ : Fin 2 => L) rotQuarter := by
  intro E _ _ f hf
  set S : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun k => rotQuarter k + Pi.single 0 L with hS
  have hm : MeasurePreserving S volume volume :=
    (measurePreserving_add_right volume _).comp measurePreserving_rotQuarter
  have emb : MeasurableEmbedding S :=
    (measurableEmbedding_addRight _).comp rotQuarterEquiv.measurableEmbedding
  have box : S ⁻¹' periodBox (fun _ : Fin 2 => L)
      =ᵐ[volume] periodBox (fun _ : Fin 2 => L) := by
    have e : S ⁻¹' periodBox (fun _ : Fin 2 => L)
        = univ.pi ![Ico (0 : ℝ) L, Ioc 0 L] := by
      ext k
      have h1 : -k 1 + L ∈ Ico 0 L ↔ k 1 ∈ Ioc 0 L := by
        simp only [mem_Ico, mem_Ioc]
        constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
      simp only [hS, mem_preimage, periodBox, mem_univ_pi, Fin.forall_fin_two, Pi.add_apply,
        rotQuarter, cons_val_zero, cons_val_one, cons_val_fin_one, Pi.single_eq_same,
        Pi.single_eq_of_ne (one_ne_zero : (1 : Fin 2) ≠ 0), add_zero, h1]
      exact and_comm
    rw [e, periodBox, volume_pi]
    refine Measure.ae_eq_set_pi fun i _ => ?_
    fin_cases i
    · simp
    · exact Ico_ae_eq_Ioc.symm
  have h := hm.setIntegral_preimage_emb emb f (periodBox fun _ : Fin 2 => L)
  rw [setIntegral_congr_set box] at h
  rw [← h]
  exact integral_congr_ae (ae_of_all _ fun k => (hf 0 _).symm)

/-! ### Charge and spin currents -/

/-- The **charge current** `(j↑ + j↓)/2` of the bands `εu`, `εd` of the two spins
(`bandCurrent` counts two spin states for one band). -/
noncomputable def chargeCurrent (e ħ τ : ℝ) (G : Fin d → ℝ) (εu εd : (Fin d → ℝ) → ℝ)
    (F : ℝ → ℝ) (E : Fin d → ℝ) : Fin d → ℝ :=
  (2 : ℝ)⁻¹ • (bandCurrent e ħ τ G εu F E + bandCurrent e ħ τ G εd F E)

/-- The **spin current** `(j↑ - j↓)/2`, in units of charge. -/
noncomputable def spinCurrent (e ħ τ : ℝ) (G : Fin d → ℝ) (εu εd : (Fin d → ℝ) → ℝ)
    (F : ℝ → ℝ) (E : Fin d → ℝ) : Fin d → ℝ :=
  (2 : ℝ)⁻¹ • (bandCurrent e ħ τ G εu F E - bandCurrent e ħ τ G εd F E)

/-- **The spin splitter**: if the diagonal mirror exchanges the spins, a field along the diagonal
drives a charge current along the field and a spin current perpendicular to it. -/
theorem spin_splitter {ε : (Fin 2 → ℝ) → ℝ} (hp : IsBoxPeriodic (fun _ : Fin 2 => L) ε)
    (E₀ : ℝ) :
    chargeCurrent e ħ τ (fun _ => L) ε (ε ∘ mirrorDiag) F ![E₀, E₀] 0
        = chargeCurrent e ħ τ (fun _ => L) ε (ε ∘ mirrorDiag) F ![E₀, E₀] 1
      ∧ spinCurrent e ħ τ (fun _ => L) ε (ε ∘ mirrorDiag) F ![E₀, E₀]
        ⬝ᵥ ![E₀, E₀] = 0 := by
  have h := bandCurrent_comp (e := e) (ħ := ħ) (τ := τ) (F := F) orth_mirrorDiagL
    isZoneSymmetry_mirrorDiag hp ![E₀, E₀]
  have hE : mirrorDiag ![E₀, E₀] = ![E₀, E₀] := by
    ext j
    fin_cases j <;> simp [mirrorDiag]
  simp only [coe_mirrorDiagL, mirrorDiagL_symm_apply, hE] at h
  rw [chargeCurrent, spinCurrent, h]
  generalize bandCurrent e ħ τ (fun _ : Fin 2 => L) ε F ![E₀, E₀] = j
  constructor
  · simp [mirrorDiag, vecHead, vecTail]
    exact add_comm _ _
  · simp [mirrorDiag, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
    ring

variable {ε : (Fin 2 → ℝ) → ℝ}

/-- With the mirror: `σ↓_xx = σ↑_yy`, so the spin conductivity has `σˢ_xy = 0` and
`σˢ_yy = -σˢ_xx`. -/
theorem conductivity_mirror (hp : IsBoxPeriodic (fun _ : Fin 2 => L) ε) (hε : ContDiff ℝ 1 ε)
    (hF : ContDiff ℝ 1 F) :
    let σ := bandConductivity e ħ τ (fun _ : Fin 2 => L)
    σ ε F 0 1 - σ (ε ∘ mirrorDiag) F 0 1 = 0
      ∧ σ ε F 1 1 - σ (ε ∘ mirrorDiag) F 1 1 = -(σ ε F 0 0 - σ (ε ∘ mirrorDiag) F 0 0) := by
  intro σ
  have h : ∀ i j, σ (ε ∘ mirrorDiag) F i j = σ ε F (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) := by
    intro i j
    have := bandConductivity_comp (e := e) (ħ := ħ) (τ := τ) orth_mirrorDiagL
      isZoneSymmetry_mirrorDiag hp hε hF i j
    rw [coe_mirrorDiagL] at this
    simp only [σ, this, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [mirrorDiag]
  have symm : σ ε F 1 0 = σ ε F 0 1 := bandConductivity_symm _ _
  simp only [h, Equiv.swap_apply_left, Equiv.swap_apply_right, symm]
  constructor <;> ring

/-- With the rotation by `π/2`: the charge conductivity `σ↑ + σ↓` is isotropic and the spin
conductivity `σ↑ - σ↓` is traceless. -/
theorem conductivity_rotation (hp : IsBoxPeriodic (fun _ : Fin 2 => L) ε) (hε : ContDiff ℝ 1 ε)
    (hF : ContDiff ℝ 1 F) :
    let σ := bandConductivity e ħ τ (fun _ : Fin 2 => L)
    σ ε F 0 0 + σ (ε ∘ rotQuarter) F 0 0 = σ ε F 1 1 + σ (ε ∘ rotQuarter) F 1 1
      ∧ σ ε F 0 1 + σ (ε ∘ rotQuarter) F 0 1 = 0
      ∧ σ ε F 1 1 - σ (ε ∘ rotQuarter) F 1 1 = -(σ ε F 0 0 - σ (ε ∘ rotQuarter) F 0 0) := by
  intro σ
  have h : ∀ i j, σ (ε ∘ rotQuarter) F i j
      = ∑ a, ∑ b, rotQuarter (Pi.single i 1) a * rotQuarter (Pi.single j 1) b * σ ε F a b :=
    fun i j => bandConductivity_comp (e := e) (ħ := ħ) (τ := τ) orth_rotQuarterL
      isZoneSymmetry_rotQuarter hp hε hF i j
  have symm : σ ε F 1 0 = σ ε F 0 1 := bandConductivity_symm _ _
  have h00 : σ (ε ∘ rotQuarter) F 0 0 = σ ε F 1 1 := by
    simp [h, Fin.sum_univ_two, rotQuarter]
  have h11 : σ (ε ∘ rotQuarter) F 1 1 = σ ε F 0 0 := by
    simp [h, Fin.sum_univ_two, rotQuarter]
  have h01 : σ (ε ∘ rotQuarter) F 0 1 = -σ ε F 0 1 := by
    simp [h, Fin.sum_univ_two, rotQuarter, symm]
  rw [h00, h11, h01]
  refine ⟨by ring, by ring, by ring⟩

end PhysicsMath.CondensedMatter.Altermagnets
