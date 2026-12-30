module

public import PhysicsMath.FluidDynamics.Rotating.RossbyWaves
public import PhysicsMath.Mathematics.PeriodBoxDeriv
public import PhysicsMath.Mathematics.ProductRule

/-!
# Energy and enstrophy of a flow in two dimensions

A smooth solution of the barotropic vorticity equation `∂ₜζ + J(ψ, ζ) + β ∂₁ψ = 0`, `ζ = Δψ`,
with the periods `L₁`, `L₂` keeps its kinetic energy `½ ∫(|∂₁ψ|² + |∂₂ψ|²)` and its enstrophy
`∫ζ²`. With `β = 0` this is Euler's equation in two dimensions.

## Physical assumptions
`IsBarotropicFlow` (`RossbyWaves.lean`) for a flow that is periodic in `x₁` and `x₂`; the
integrals are taken in the plane `x₃ = 0`.

## Main definitions
- `planarEnergy`, `enstrophy`

## Main results
- `IsBarotropicFlow.planarEnergy_eq`, `IsBarotropicFlow.enstrophy_eq`

## Not covered
The existence of solutions and the representation of the integrals by Fourier modes.

## References
- R. Fjørtoft, *On the Changes in the Spectral Distribution of Kinetic Energy for
  Twodimensional, Nondivergent Flow*, Tellus **5**, 225 (1953)
-/

@[expose] public section

open MeasureTheory Function PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics

namespace PhysicsMath.FluidDynamics.Rotating

/-- The point `(t, y₁, y₂, 0)`. -/
def planePoint (t : ℝ) (y : Fin 2 → ℝ) : Event := ![t, y 0, y 1, 0]

/-- The kinetic energy per density and period cell, `½ ∫(|∂₁ψ|² + |∂₂ψ|²)`. -/
noncomputable def planarEnergy (L₁ L₂ : ℝ) (ψ : ScalarField) (t : ℝ) : ℝ :=
  ∫ y in periodBox ![L₁, L₂],
    1 / 2 * (partialDeriv 1 ψ (planePoint t y) ^ 2 + partialDeriv 2 ψ (planePoint t y) ^ 2)

/-- The **enstrophy** of a period cell, `∫(Δψ)²`. -/
noncomputable def enstrophy (L₁ L₂ : ℝ) (ψ : ScalarField) (t : ℝ) : ℝ :=
  ∫ y in periodBox ![L₁, L₂], horizontalLaplacian ψ (planePoint t y) ^ 2

private theorem continuous_planePoint :
    Continuous fun p : ℝ × (Fin 2 → ℝ) => planePoint p.1 p.2 := by
  unfold planePoint
  fun_prop

/-- The integral of a horizontal divergence of periodic fields vanishes. -/
private theorem integral_div_eq_zero {L₁ L₂ : ℝ} (h1 : 0 < L₁) (h2 : 0 < L₂) {A B : ScalarField}
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B) (pA1 : Periodic A (Pi.single 1 L₁))
    (pA2 : Periodic A (Pi.single 2 L₂)) (pB1 : Periodic B (Pi.single 1 L₁))
    (pB2 : Periodic B (Pi.single 2 L₂)) (t : ℝ) :
    ∫ y in periodBox ![L₁, L₂],
      (partialDeriv 1 A (planePoint t y) + partialDeriv 2 B (planePoint t y)) = 0 := by
  have hG : ∀ i : Fin 2, 0 < (![L₁, L₂] : Fin 2 → ℝ) i := fun i => by
    fin_cases i
    exacts [h1, h2]
  set M : (Fin 2 → ℝ) →L[ℝ] Event := ContinuousLinearMap.pi
    ![0, ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1, 0] with hM
  have split : ∀ y, planePoint t y = ![t, 0, 0, 0] + M y := fun y => by
    funext κ
    fin_cases κ <;> simp [planePoint, hM]
  have dp : ∀ y : Fin 2 → ℝ, HasFDerivAt (planePoint t) M y := fun y => by
    rw [funext split]
    exact M.hasFDerivAt.const_add _
  have cp : ContDiff ℝ 1 (planePoint t) := by
    rw [funext split]
    exact contDiff_const.add M.contDiff
  have m0 : M (Pi.single 0 1) = Pi.single 1 1 := by
    funext κ
    fin_cases κ <;> simp [hM]
  have m1 : M (Pi.single 1 1) = Pi.single 2 1 := by
    funext κ
    fin_cases κ <;> simp [hM]
  have zero : ∀ (C : ScalarField), ContDiff ℝ 1 C → Periodic C (Pi.single 1 L₁) →
      Periodic C (Pi.single 2 L₂) → ∀ (i : Fin 2) (κ : Fin 4), M (Pi.single i 1) = Pi.single κ 1 →
      ∫ y in periodBox ![L₁, L₂], partialDeriv κ C (planePoint t y) = 0 := by
    intro C hC p1 p2 i κ hm
    have per : IsBoxPeriodic ![L₁, L₂] (fun y => C (planePoint t y)) := by
      intro j y
      have e : planePoint t (y + Pi.single j ((![L₁, L₂] : Fin 2 → ℝ) j))
          = planePoint t y + M (Pi.single j ((![L₁, L₂] : Fin 2 → ℝ) j)) := by
        rw [split, split, map_add, add_assoc]
      have s : ∀ (i : Fin 2) (L : ℝ), M (Pi.single i L) = L • M (Pi.single i 1) := fun i L => by
        rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
      change C _ = C _
      rw [e, s]
      fin_cases j
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, m0, ← Pi.single_smul, smul_eq_mul, mul_one]
        exact p1 _
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, m1,
          ← Pi.single_smul, smul_eq_mul, mul_one]
        exact p2 _
    have h := setIntegral_periodBox_fderiv hG (hC.comp cp) per (Pi.single i 1)
    have e : ∀ y, fderiv ℝ (C ∘ planePoint t) y (Pi.single i 1)
        = partialDeriv κ C (planePoint t y) := fun y => by
      rw [((hC.differentiable one_ne_zero _).hasFDerivAt.comp y (dp y)).fderiv,
        ContinuousLinearMap.comp_apply, hm, partialDeriv]
    simpa only [e] using h
  have c : ∀ (C : ScalarField), ContDiff ℝ 1 C → ∀ κ : Fin 4,
      IntegrableOn (fun y => partialDeriv κ C (planePoint t y)) (periodBox ![L₁, L₂]) :=
    fun C hC κ => integrableOn_periodBox ((continuous_partialDeriv hC).comp cp.continuous)
  rw [integral_add (c A hA 1) (c B hB 2), zero A hA pA1 pA2 0 1 m0, zero B hB pB1 pB2 1 2 m1,
    add_zero]

/-- The time derivative of the integral of a smooth field over a cell. -/
private theorem hasDerivAt_cell {L₁ L₂ : ℝ} {F : ScalarField} (hF : ContDiff ℝ 1 F) (t : ℝ) :
    HasDerivAt (fun s => ∫ y in periodBox ![L₁, L₂], F (planePoint s y))
      (∫ y in periodBox ![L₁, L₂], partialDeriv 0 F (planePoint t y)) t := by
  have c0 : Continuous (partialDeriv 0 F) := continuous_partialDeriv hF
  refine hasDerivAt_setIntegral_periodBox (F := fun s y => F (planePoint s y))
    (F' := fun s y => partialDeriv 0 F (planePoint s y))
    (hF.continuous.comp continuous_planePoint) (c0.comp continuous_planePoint) (fun s y => ?_) t
  have e : ∀ r, planePoint r y = ![0, y 0, y 1, 0] + r • (Pi.single 0 1 : Event) := fun r => by
    funext κ
    fin_cases κ <;> simp [planePoint]
  have d : HasDerivAt (fun r => planePoint r y) (Pi.single 0 1) s := by
    rw [funext e]
    exact (((hasDerivAt_id s).smul_const (Pi.single 0 1 : Event)).const_add _).congr_deriv
      (one_smul ℝ _)
  exact (hF.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s d

namespace IsBarotropicFlow

variable {β L₁ L₂ : ℝ} {ψ : ScalarField}

private theorem smooth (H : IsBarotropicFlow β ψ) :
    (∀ i : Fin 4, ContDiff ℝ 2 (partialDeriv i ψ))
      ∧ (∀ i j : Fin 4, ContDiff ℝ 1 (partialDeriv i (partialDeriv j ψ)))
      ∧ ContDiff ℝ 1 (horizontalLaplacian ψ) := by
  have a : ∀ i : Fin 4, ContDiff ℝ 2 (partialDeriv i ψ) := fun i =>
    contDiff_partialDeriv (n := 2) H.contDiff_stream
  have b : ∀ i j : Fin 4, ContDiff ℝ 1 (partialDeriv i (partialDeriv j ψ)) := fun i j =>
    contDiff_partialDeriv (n := 1) (a j)
  exact ⟨a, b, (b 1 1).add (b 2 2)⟩

private theorem periodic_horizontalLaplacian {c : Event} (h : Periodic ψ c) :
    Periodic (horizontalLaplacian ψ) c := fun x => by
  simp only [horizontalLaplacian, periodic_partialDeriv (periodic_partialDeriv h 1) 1 x,
    periodic_partialDeriv (periodic_partialDeriv h 2) 2 x]

/-! The enstrophy density `ζ²` changes by the divergence of the following flux. -/

private noncomputable def enstrophyFluxOne (β : ℝ) (ψ : ScalarField) : ScalarField := fun x =>
  horizontalLaplacian ψ x * horizontalLaplacian ψ x * partialDeriv 2 ψ x
    - β * (partialDeriv 1 ψ x * partialDeriv 1 ψ x - partialDeriv 2 ψ x * partialDeriv 2 ψ x)

private noncomputable def enstrophyFluxTwo (β : ℝ) (ψ : ScalarField) : ScalarField := fun x =>
  -(horizontalLaplacian ψ x * horizontalLaplacian ψ x * partialDeriv 1 ψ x)
    - 2 * β * (partialDeriv 1 ψ x * partialDeriv 2 ψ x)

private theorem contDiff_enstrophyFlux (H : IsBarotropicFlow β ψ) :
    ContDiff ℝ 1 (enstrophyFluxOne β ψ) ∧ ContDiff ℝ 1 (enstrophyFluxTwo β ψ) := by
  obtain ⟨c1, _, cz⟩ := H.smooth
  have c3 : ∀ i : Fin 4, ContDiff ℝ 1 (partialDeriv i ψ) := fun i => (c1 i).of_le one_le_two
  exact ⟨((cz.mul cz).mul (c3 2)).sub
      (contDiff_const.mul (((c3 1).mul (c3 1)).sub ((c3 2).mul (c3 2)))),
    ((cz.mul cz).mul (c3 1)).neg.sub (contDiff_const.mul ((c3 1).mul (c3 2)))⟩

private theorem periodic_enstrophyFlux (β : ℝ) {c : Event} (h : Periodic ψ c) :
    Periodic (enstrophyFluxOne β ψ) c ∧ Periodic (enstrophyFluxTwo β ψ) c := by
  have hz := periodic_horizontalLaplacian h
  have h1 := periodic_partialDeriv h 1
  have h2 := periodic_partialDeriv h 2
  exact ⟨fun x => by simp only [enstrophyFluxOne, hz x, h1 x, h2 x],
    fun x => by simp only [enstrophyFluxTwo, hz x, h1 x, h2 x]⟩

private theorem partialDeriv_enstrophy (H : IsBarotropicFlow β ψ) (x : Event) :
    partialDeriv 0 (fun y => horizontalLaplacian ψ y * horizontalLaplacian ψ y) x
      = partialDeriv 1 (enstrophyFluxOne β ψ) x + partialDeriv 2 (enstrophyFluxTwo β ψ) x := by
  obtain ⟨c1, _, cz⟩ := H.smooth
  have c3 : ∀ i : Fin 4, ContDiff ℝ 1 (partialDeriv i ψ) := fun i => (c1 i).of_le one_le_two
  set ζ := horizontalLaplacian ψ with hζ
  set p := partialDeriv 1 ψ with hp
  set q := partialDeriv 2 ψ with hq
  have dz : DifferentiableAt ℝ ζ x := cz.differentiable one_ne_zero x
  have dp : DifferentiableAt ℝ p x := (c3 1).differentiable one_ne_zero x
  have dq : DifferentiableAt ℝ q x := (c3 2).differentiable one_ne_zero x
  have dzz : DifferentiableAt ℝ (fun x => ζ x * ζ x) x := dz.mul dz
  have eA : partialDeriv 1 (enstrophyFluxOne β ψ) x = 2 * ζ x * partialDeriv 1 ζ x * q x
      + ζ x * ζ x * partialDeriv 1 q x
      - β * (2 * p x * partialDeriv 1 p x - 2 * q x * partialDeriv 1 q x) := by
    have i1 : DifferentiableAt ℝ (fun x => ζ x * ζ x * q x) x := dzz.mul dq
    have i2 : DifferentiableAt ℝ (fun x => p x * p x) x := dp.mul dp
    have i3 : DifferentiableAt ℝ (fun x => q x * q x) x := dq.mul dq
    have i4 : DifferentiableAt ℝ (fun x => p x * p x - q x * q x) x := i2.sub i3
    unfold enstrophyFluxOne
    rw [← hζ, ← hp, ← hq, partialDeriv_sub i1 (i4.const_mul β), partialDeriv_mul dzz dq,
      partialDeriv_mul dz dz, partialDeriv_const_mul _ i4, partialDeriv_sub i2 i3,
      partialDeriv_mul dp dp, partialDeriv_mul dq dq]
    ring
  have eB : partialDeriv 2 (enstrophyFluxTwo β ψ) x = -(2 * ζ x * partialDeriv 2 ζ x * p x
      + ζ x * ζ x * partialDeriv 2 p x)
      - 2 * β * (partialDeriv 2 p x * q x + p x * partialDeriv 2 q x) := by
    have i1 : DifferentiableAt ℝ (fun x => ζ x * ζ x * p x) x := dzz.mul dp
    have i2 : DifferentiableAt ℝ (fun x => p x * q x) x := dp.mul dq
    have i3 : DifferentiableAt ℝ (fun x => -(ζ x * ζ x * p x)) x := i1.neg
    unfold enstrophyFluxTwo
    rw [← hζ, ← hp, ← hq, partialDeriv_sub i3 (i2.const_mul (2 * β)), partialDeriv_neg,
      partialDeriv_mul dzz dp, partialDeriv_mul dz dz, partialDeriv_const_mul _ i2,
      partialDeriv_mul dp dq]
    ring
  have cm : partialDeriv 2 p x = partialDeriv 1 q x :=
    partialDeriv_comm (H.contDiff_stream.of_le (by norm_num)) 2 1 x
  have eq := H.eq x
  rw [jacobian, ← hζ, ← hp, ← hq] at eq
  have lap : ζ x = partialDeriv 1 p x + partialDeriv 2 q x := by
    rw [hζ, hp, hq, horizontalLaplacian]
  have pd : partialDeriv 0 (fun x => ζ x * ζ x) x = 2 * ζ x * partialDeriv 0 ζ x := by
    rw [partialDeriv_mul dz dz]
    ring
  rw [pd, eA, eB, cm]
  linear_combination 2 * ζ x * eq - 2 * β * p x * lap

/-- **The enstrophy of a periodic flow is constant.** -/
theorem enstrophy_eq (H : IsBarotropicFlow β ψ) (h1 : 0 < L₁) (h2 : 0 < L₂)
    (p1 : Periodic ψ (Pi.single 1 L₁)) (p2 : Periodic ψ (Pi.single 2 L₂)) (t t' : ℝ) :
    enstrophy L₁ L₂ ψ t = enstrophy L₁ L₂ ψ t' := by
  have cz := H.smooth.2.2
  have d : ∀ s, HasDerivAt (enstrophy L₁ L₂ ψ) 0 s := by
    intro s
    have e : enstrophy L₁ L₂ ψ = fun s => ∫ y in periodBox ![L₁, L₂],
        horizontalLaplacian ψ (planePoint s y) * horizontalLaplacian ψ (planePoint s y) := by
      funext r
      simp only [enstrophy, sq]
    rw [e]
    refine (hasDerivAt_cell (cz.mul cz) s).congr_deriv ?_
    simp only [H.partialDeriv_enstrophy]
    exact integral_div_eq_zero h1 h2 H.contDiff_enstrophyFlux.1 H.contDiff_enstrophyFlux.2
      (periodic_enstrophyFlux β p1).1 (periodic_enstrophyFlux β p2).1
      (periodic_enstrophyFlux β p1).2 (periodic_enstrophyFlux β p2).2 s
  exact is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t t'

/-! The energy density `|∇ψ|²/2` changes by the divergence of the following flux. -/

private noncomputable def energyFluxOne (β : ℝ) (ψ : ScalarField) : ScalarField := fun x =>
  ψ x * partialDeriv 1 (partialDeriv 0 ψ) x
    - ψ x * partialDeriv 2 ψ x * horizontalLaplacian ψ x + β / 2 * (ψ x * ψ x)

private noncomputable def energyFluxTwo (ψ : ScalarField) : ScalarField := fun x =>
  ψ x * partialDeriv 2 (partialDeriv 0 ψ) x + ψ x * partialDeriv 1 ψ x * horizontalLaplacian ψ x

private theorem contDiff_energyFlux (H : IsBarotropicFlow β ψ) :
    ContDiff ℝ 1 (energyFluxOne β ψ) ∧ ContDiff ℝ 1 (energyFluxTwo ψ) := by
  obtain ⟨c1, c2, cz⟩ := H.smooth
  have c3 : ∀ i : Fin 4, ContDiff ℝ 1 (partialDeriv i ψ) := fun i => (c1 i).of_le one_le_two
  have c0 : ContDiff ℝ 1 ψ := H.contDiff_stream.of_le (by norm_num)
  exact ⟨((c0.mul (c2 1 0)).sub ((c0.mul (c3 2)).mul cz)).add (contDiff_const.mul (c0.mul c0)),
    (c0.mul (c2 2 0)).add ((c0.mul (c3 1)).mul cz)⟩

private theorem periodic_energyFlux (β : ℝ) {c : Event} (h : Periodic ψ c) :
    Periodic (energyFluxOne β ψ) c ∧ Periodic (energyFluxTwo ψ) c := by
  have hz := periodic_horizontalLaplacian h
  have h1 := periodic_partialDeriv h 1
  have h2 := periodic_partialDeriv h 2
  have a := periodic_partialDeriv (periodic_partialDeriv h 0) 1
  have b := periodic_partialDeriv (periodic_partialDeriv h 0) 2
  exact ⟨fun x => by simp only [energyFluxOne, hz x, h x, h2 x, a x],
    fun x => by simp only [energyFluxTwo, hz x, h x, h1 x, b x]⟩

/-- The time derivative of the vorticity is the Laplacian of the time derivative of `ψ`. -/
private theorem partialDeriv_time_horizontalLaplacian (H : IsBarotropicFlow β ψ) (x : Event) :
    partialDeriv 0 (horizontalLaplacian ψ) x
      = partialDeriv 1 (partialDeriv 1 (partialDeriv 0 ψ)) x
        + partialDeriv 2 (partialDeriv 2 (partialDeriv 0 ψ)) x := by
  obtain ⟨c1, c2, _⟩ := H.smooth
  have c2ψ : ContDiff ℝ 2 ψ := H.contDiff_stream.of_le (by norm_num)
  have swap : ∀ i : Fin 4, partialDeriv 0 (partialDeriv i (partialDeriv i ψ)) x
      = partialDeriv i (partialDeriv i (partialDeriv 0 ψ)) x := by
    intro i
    rw [partialDeriv_comm (c1 i) 0 i]
    have e : partialDeriv 0 (partialDeriv i ψ) = partialDeriv i (partialDeriv 0 ψ) :=
      funext fun y => partialDeriv_comm c2ψ 0 i y
    rw [e]
  have i : ∀ i : Fin 4, DifferentiableAt ℝ (partialDeriv i (partialDeriv i ψ)) x := fun i =>
    (c2 i i).differentiable one_ne_zero x
  unfold horizontalLaplacian
  rw [partialDeriv_add (i 1) (i 2), swap 1, swap 2]

private theorem partialDeriv_energy (H : IsBarotropicFlow β ψ) (x : Event) :
    partialDeriv 0 (fun y => 1 / 2 * (partialDeriv 1 ψ y * partialDeriv 1 ψ y
        + partialDeriv 2 ψ y * partialDeriv 2 ψ y)) x
      = partialDeriv 1 (energyFluxOne β ψ) x + partialDeriv 2 (energyFluxTwo ψ) x := by
  obtain ⟨c1, c2, cz⟩ := H.smooth
  have c3 : ∀ i : Fin 4, ContDiff ℝ 1 (partialDeriv i ψ) := fun i => (c1 i).of_le one_le_two
  have c2ψ : ContDiff ℝ 2 ψ := H.contDiff_stream.of_le (by norm_num)
  have zt := H.partialDeriv_time_horizontalLaplacian x
  set ζ := horizontalLaplacian ψ with hζ
  set p := partialDeriv 1 ψ with hp
  set q := partialDeriv 2 ψ with hq
  set a := partialDeriv 1 (partialDeriv 0 ψ) with ha
  set b := partialDeriv 2 (partialDeriv 0 ψ) with hb
  have dψ : DifferentiableAt ℝ ψ x := c2ψ.differentiable two_ne_zero x
  have dz : DifferentiableAt ℝ ζ x := cz.differentiable one_ne_zero x
  have dp : DifferentiableAt ℝ p x := (c3 1).differentiable one_ne_zero x
  have dq : DifferentiableAt ℝ q x := (c3 2).differentiable one_ne_zero x
  have da : DifferentiableAt ℝ a x := (c2 1 0).differentiable one_ne_zero x
  have db : DifferentiableAt ℝ b x := (c2 2 0).differentiable one_ne_zero x
  have pt : partialDeriv 0 p x = a x := partialDeriv_comm c2ψ 0 1 x
  have qt : partialDeriv 0 q x = b x := partialDeriv_comm c2ψ 0 2 x
  have eF : partialDeriv 0 (fun y => 1 / 2 * (p y * p y + q y * q y)) x
      = p x * a x + q x * b x := by
    have i1 : DifferentiableAt ℝ (fun x => p x * p x) x := dp.mul dp
    have i2 : DifferentiableAt ℝ (fun x => q x * q x) x := dq.mul dq
    have i3 : DifferentiableAt ℝ (fun x => p x * p x + q x * q x) x := i1.add i2
    rw [partialDeriv_const_mul _ i3, partialDeriv_add i1 i2, partialDeriv_mul dp dp,
      partialDeriv_mul dq dq, pt, qt]
    ring
  have eA : partialDeriv 1 (energyFluxOne β ψ) x = p x * a x + ψ x * partialDeriv 1 a x
      - ((p x * q x + ψ x * partialDeriv 1 q x) * ζ x + ψ x * q x * partialDeriv 1 ζ x)
      + β * (ψ x * p x) := by
    have i1 : DifferentiableAt ℝ (fun x => ψ x * a x) x := dψ.mul da
    have i2 : DifferentiableAt ℝ (fun x => ψ x * q x) x := dψ.mul dq
    have i3 : DifferentiableAt ℝ (fun x => ψ x * q x * ζ x) x := i2.mul dz
    have i4 : DifferentiableAt ℝ (fun x => ψ x * ψ x) x := dψ.mul dψ
    have i5 : DifferentiableAt ℝ (fun x => ψ x * a x - ψ x * q x * ζ x) x := i1.sub i3
    unfold energyFluxOne
    rw [← ha, ← hq, ← hζ, partialDeriv_add i5 (i4.const_mul (β / 2)), partialDeriv_sub i1 i3,
      partialDeriv_mul dψ da, partialDeriv_mul i2 dz, partialDeriv_mul dψ dq,
      partialDeriv_const_mul _ i4, partialDeriv_mul dψ dψ, ← hp]
    ring
  have eB : partialDeriv 2 (energyFluxTwo ψ) x = q x * b x + ψ x * partialDeriv 2 b x
      + ((q x * p x + ψ x * partialDeriv 2 p x) * ζ x + ψ x * p x * partialDeriv 2 ζ x) := by
    have i1 : DifferentiableAt ℝ (fun x => ψ x * b x) x := dψ.mul db
    have i2 : DifferentiableAt ℝ (fun x => ψ x * p x) x := dψ.mul dp
    have i3 : DifferentiableAt ℝ (fun x => ψ x * p x * ζ x) x := i2.mul dz
    unfold energyFluxTwo
    rw [← hb, ← hp, ← hζ, partialDeriv_add i1 i3, partialDeriv_mul dψ db, partialDeriv_mul i2 dz,
      partialDeriv_mul dψ dp, ← hq]
  have cm : partialDeriv 2 p x = partialDeriv 1 q x := partialDeriv_comm c2ψ 2 1 x
  have eq := H.eq x
  rw [jacobian, ← hζ, ← hp, ← hq, zt] at eq
  rw [eF, eA, eB, cm]
  linear_combination (-ψ x) * eq

/-- **The kinetic energy of a periodic flow is constant.** -/
theorem planarEnergy_eq (H : IsBarotropicFlow β ψ) (h1 : 0 < L₁) (h2 : 0 < L₂)
    (p1 : Periodic ψ (Pi.single 1 L₁)) (p2 : Periodic ψ (Pi.single 2 L₂)) (t t' : ℝ) :
    planarEnergy L₁ L₂ ψ t = planarEnergy L₁ L₂ ψ t' := by
  have c3 : ∀ i : Fin 4, ContDiff ℝ 1 (partialDeriv i ψ) := fun i =>
    (H.smooth.1 i).of_le one_le_two
  have cF : ContDiff ℝ 1 fun y => 1 / 2 * (partialDeriv 1 ψ y * partialDeriv 1 ψ y
      + partialDeriv 2 ψ y * partialDeriv 2 ψ y) :=
    contDiff_const.mul (((c3 1).mul (c3 1)).add ((c3 2).mul (c3 2)))
  have d : ∀ s, HasDerivAt (planarEnergy L₁ L₂ ψ) 0 s := by
    intro s
    have e : planarEnergy L₁ L₂ ψ = fun s => ∫ y in periodBox ![L₁, L₂],
        1 / 2 * (partialDeriv 1 ψ (planePoint s y) * partialDeriv 1 ψ (planePoint s y)
          + partialDeriv 2 ψ (planePoint s y) * partialDeriv 2 ψ (planePoint s y)) := by
      funext r
      simp only [planarEnergy, sq]
    rw [e]
    refine (hasDerivAt_cell cF s).congr_deriv ?_
    simp only [H.partialDeriv_energy]
    exact integral_div_eq_zero h1 h2 H.contDiff_energyFlux.1 H.contDiff_energyFlux.2
      (periodic_energyFlux β p1).1 (periodic_energyFlux β p2).1
      (periodic_energyFlux β p1).2 (periodic_energyFlux β p2).2 s
  exact is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t t'

end IsBarotropicFlow

end PhysicsMath.FluidDynamics.Rotating
