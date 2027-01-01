module

public import PhysicsMath.Electromagnetism.Electrostatics.Coulomb
public import PhysicsMath.Electromagnetism.MovingCharge.RetardedTime
public import PhysicsMath.Electromagnetism.Radiation.Poynting

/-!
# The potentials and fields of a moving point charge (Liénard and Wiechert)

With the retarded time `s` of the event `(t, x)`, `R = x - r(s)`, `v = r'(s)`, `a = r''(s)`,
`n = R/|R|` and `κ = 1 - n·v`, the potentials of a charge `q` are `φ = q/(4π κ |R|)` and `φ v`.
Away from the path they give
`E = (q/4π) [(1 - v²)(n - v)/(κ³ |R|²) + n × ((n - v) × a)/(κ³ |R|)]`, `B = n × E`.
The first term falls off like the field of Coulomb; the second, which needs an acceleration, is
perpendicular to `n` and falls off like `1/|R|`.

That these potentials solve Maxwell's equations with the charge as their source is proved in
`Source.lean`.

## Physical assumptions
- None beyond the Maxwell theory. The path `r` and the charge `q` describe the system; the path is
  slower than light by a fixed margin.
- Heaviside–Lorentz units with `c = 1`.

## Main definitions
- `movingPotential q r`
- `lwElectricField q R v a`: the electric field as a function of the values at the retarded time

## Main results
- `movingPotential_const`: at rest it is Coulomb's potential
- `electricField_movingPotential`, `magneticField_movingPotential`
- `lwElectricField_eq`: the split into the two terms
- `poyntingVector_movingPotential`: `E × B = |E|² n - (E·n) E`
- `fields_movingPotential_congr`: causality

## Not covered
- The fields on the path.
- Forces of the field on the charge itself (radiation reaction).

## References
- A. Liénard, *Champ électrique et magnétique produit par une charge électrique concentrée en un
  point et animée d'un mouvement quelconque*, L'Éclairage Électrique **16** (1898) 5
- E. Wiechert, *Elektrodynamische Elementargesetze*, Ann. Phys. **309** (1901) 667
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §63
- J. D. Jackson, *Classical Electrodynamics*, 3rd ed., ch. 14
-/

@[expose] public section

open Filter Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell PhysicsMath.Electromagnetism.Electrostatics
open PhysicsMath.Electromagnetism.Radiation
open scoped Topology ContDiff Real

namespace PhysicsMath.Electromagnetism.MovingCharge

variable {r : ℝ → Space} {β q : ℝ} {x : FourVector}

/-- The **Liénard–Wiechert potential** of a charge `q` on the path `r`, with covariant components
`A_μ = (φ, -φ v)`, where `φ = q/(4π (|R| - R·v))` and `v` is the velocity at the retarded time.
It is meaningful away from the path. -/
noncomputable def movingPotential (q : ℝ) (r : ℝ → Space) : Potential := fun x =>
  Fin.cons (q / (4 * π * retardedDistance r x))
    fun i => -(q / (4 * π * retardedDistance r x) * deriv r (retardedTime r x) i)

/-- A charge at rest has the **Coulomb potential** and no vector potential. -/
theorem movingPotential_const (q : ℝ) (c : Space) (x : FourVector) :
    movingPotential q (fun _ => c) x = Fin.cons (coulombPotential q (spatial x - c)) 0 := by
  have h : retardedDistance (fun _ => c) x = radius (spatial x - c) := by
    simp [retardedDistance, retardedSeparation]
  funext μ
  refine Fin.cases ?_ (fun i => ?_) μ <;>
    simp [movingPotential, h, coulombPotential_eq]

/-! ### Derivatives of the quantities at the retarded time -/

/-- The derivative of a function of the retarded time. -/
theorem SlowerThanLight.partialDeriv_comp_retardedTime (h : SlowerThanLight r β)
    (hx : spatial x ≠ r (x 0)) {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' (retardedTime r x))
    (μ : Fin 4) :
    partialDeriv μ (fun y => f (retardedTime r y)) x
      = f' * partialDeriv μ (retardedTime r) x := by
  have h1 : HasFDerivAt (fun y => f (retardedTime r y))
      (f' • fderiv ℝ (retardedTime r) x) x :=
    hf.comp_hasFDerivAt x (h.differentiableAt_retardedTime hx).hasFDerivAt
  rw [partialDeriv, partialDeriv, h1.fderiv, _root_.smul_apply, smul_eq_mul]

/-- The derivative of the distance `κ|R|`:
`∂_μ (κ|R|) = δ_μ0 - δ_μi v_i - (∂_μ s) (1 - v² + R·a)`. -/
theorem SlowerThanLight.partialDeriv_retardedDistance (h : SlowerThanLight r β)
    (hx : spatial x ≠ r (x 0)) (μ : Fin 4) :
    partialDeriv μ (retardedDistance r) x
      = (Pi.single μ 1 : FourVector) 0
        - spatial (Pi.single μ 1) ⬝ᵥ deriv r (retardedTime r x)
        - partialDeriv μ (retardedTime r) x
          * (1 - deriv r (retardedTime r x) ⬝ᵥ deriv r (retardedTime r x)
            + retardedSeparation r x ⬝ᵥ deriv (deriv r) (retardedTime r x)) := by
  have hs := (h.differentiableAt_retardedTime hx).hasFDerivAt
  set L := fderiv ℝ (retardedTime r) x with hL
  have hr : HasDerivAt r (deriv r (retardedTime r x)) (retardedTime r x) :=
    (h.differentiable _).hasDerivAt
  have hv : HasDerivAt (deriv r) (deriv (deriv r) (retardedTime r x)) (retardedTime r x) :=
    (h.contDiff.deriv'.differentiable one_ne_zero _).hasDerivAt
  have h0 : HasFDerivAt (fun y : FourVector => y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt
  have hR : ∀ i : Fin 3, HasFDerivAt (fun y => y i.succ - r (retardedTime r y) i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i.succ
        - deriv r (retardedTime r x) i • L) x := fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i.succ).hasFDerivAt).sub
      ((hasDerivAt_pi.1 hr i).comp_hasFDerivAt x hs)
  have hV : ∀ i : Fin 3, HasFDerivAt (fun y => deriv r (retardedTime r y) i)
      (deriv (deriv r) (retardedTime r x) i • L) x := fun i =>
    (hasDerivAt_pi.1 hv i).comp_hasFDerivAt x hs
  have e : retardedDistance r = fun y => y 0 - retardedTime r y
      - ∑ i : Fin 3, (y i.succ - r (retardedTime r y) i) * deriv r (retardedTime r y) i := by
    funext y
    rw [retardedDistance, h.radius_retardedSeparation]
    simp only [dotProduct, retardedSeparation, Pi.sub_apply, spatial_apply]
  have hD := (h0.sub hs).sub
    (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hR i).mul (hV i))
  have hD' : HasFDerivAt (retardedDistance r) _ x :=
    hD.congr_of_eventuallyEq (Eventually.of_forall fun y => congrFun e y)
  rw [partialDeriv, partialDeriv, ← hL, hD'.fderiv]
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three,
    retardedSeparation, spatial_apply, Pi.sub_apply]
  ring

theorem SlowerThanLight.differentiableAt_retardedDistance (h : SlowerThanLight r β)
    (hx : spatial x ≠ r (x 0)) : DifferentiableAt ℝ (retardedDistance r) x := by
  have hs := h.differentiableAt_retardedTime hx
  have e : retardedDistance r = fun y => y 0 - retardedTime r y
      - ∑ i : Fin 3, (y i.succ - r (retardedTime r y) i) * deriv r (retardedTime r y) i := by
    funext y
    rw [retardedDistance, h.radius_retardedSeparation]
    simp only [dotProduct, retardedSeparation, Pi.sub_apply, spatial_apply]
  have h0 : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y : FourVector => y μ) x := fun μ =>
    differentiableAt_apply μ x
  rw [e]
  refine ((h0 0).sub hs).sub (DifferentiableAt.fun_sum fun i _ => ?_)
  refine ((h0 _).sub ?_).mul ?_
  · exact DifferentiableAt.comp (g := fun s => r s i) x
      ((differentiable_pi.1 h.differentiable i) _) hs
  · exact DifferentiableAt.comp (g := fun s => deriv r s i) x
      ((differentiable_pi.1 (h.contDiff.deriv'.differentiable one_ne_zero) i) _) hs

theorem SlowerThanLight.differentiableAt_velocity (h : SlowerThanLight r β)
    (hx : spatial x ≠ r (x 0)) (i : Fin 3) :
    DifferentiableAt ℝ (fun y => deriv r (retardedTime r y) i) x :=
  DifferentiableAt.comp (g := fun s => deriv r s i) x
    ((differentiable_pi.1 (h.contDiff.deriv'.differentiable one_ne_zero) i) _)
    (h.differentiableAt_retardedTime hx)

/-! ### Derivatives of the potential -/

theorem SlowerThanLight.differentiableAt_scalar (h : SlowerThanLight r β)
    (hx : spatial x ≠ r (x 0)) (q : ℝ) :
    DifferentiableAt ℝ (fun y => q / (4 * π * retardedDistance r y)) x := by
  have h4 : (4 : ℝ) * π ≠ 0 := by positivity
  have h1 : DifferentiableAt ℝ (fun y => 4 * π * retardedDistance r y) x :=
    (h.differentiableAt_retardedDistance hx).const_mul (4 * π)
  have h2 : DifferentiableAt ℝ (fun _ : FourVector => q) x := differentiableAt_const q
  simp only [div_eq_mul_inv]
  exact h2.mul (h1.inv (mul_ne_zero h4 (h.retardedDistance_pos hx).ne'))

theorem SlowerThanLight.partialDeriv_scalar (h : SlowerThanLight r β)
    (hx : spatial x ≠ r (x 0)) (q : ℝ) (μ : Fin 4) :
    partialDeriv μ (fun y => q / (4 * π * retardedDistance r y)) x
      = -(q / (4 * π)) * partialDeriv μ (retardedDistance r) x / retardedDistance r x ^ 2 := by
  have hD := (h.retardedDistance_pos hx).ne'
  have hu : HasDerivAt (fun u => q / (4 * π * u))
      (-(q / (4 * π)) / retardedDistance r x ^ 2) (retardedDistance r x) := by
    have h1 := (hasDerivAt_inv hD).const_mul (q / (4 * π))
    have e : (fun u => q / (4 * π * u)) = fun u => q / (4 * π) * u⁻¹ :=
      funext fun u => by rw [← div_div, div_eq_mul_inv]
    rw [e]
    exact h1.congr_deriv (by ring)
  have h2 : HasFDerivAt (fun y => q / (4 * π * retardedDistance r y))
      ((-(q / (4 * π)) / retardedDistance r x ^ 2) • fderiv ℝ (retardedDistance r) x) x :=
    hu.comp_hasFDerivAt x (h.differentiableAt_retardedDistance hx).hasFDerivAt
  rw [partialDeriv, partialDeriv, h2.fderiv, _root_.smul_apply, smul_eq_mul]
  ring

theorem partialDeriv_movingPotential_zero (q : ℝ) (r : ℝ → Space) (x : FourVector) (μ : Fin 4) :
    partialDeriv μ (fun y => movingPotential q r y 0) x
      = partialDeriv μ (fun y => q / (4 * π * retardedDistance r y)) x := by
  simp only [movingPotential, Fin.cons_zero]

theorem SlowerThanLight.partialDeriv_movingPotential_succ (h : SlowerThanLight r β)
    (hx : spatial x ≠ r (x 0)) (μ : Fin 4) (i : Fin 3) :
    partialDeriv μ (fun y => movingPotential q r y i.succ) x
      = -(partialDeriv μ (fun y => q / (4 * π * retardedDistance r y)) x
          * deriv r (retardedTime r x) i
        + q / (4 * π * retardedDistance r x)
          * (deriv (deriv r) (retardedTime r x) i * partialDeriv μ (retardedTime r) x)) := by
  have hv : HasDerivAt (fun s => deriv r s i) (deriv (deriv r) (retardedTime r x) i)
      (retardedTime r x) :=
    hasDerivAt_pi.1 (h.contDiff.deriv'.differentiable one_ne_zero _).hasDerivAt i
  have e : (fun y => movingPotential q r y i.succ) = fun y =>
      -(q / (4 * π * retardedDistance r y) * deriv r (retardedTime r y) i) := by
    simp only [movingPotential, Fin.cons_succ]
  rw [e, partialDeriv_neg, partialDeriv_mul (h.differentiableAt_scalar hx q)
      (h.differentiableAt_velocity hx i), h.partialDeriv_comp_retardedTime hx hv]

/-! ### The fields -/

/-- The electric field of a moving charge, as a function of the separation `R` from the charge at
the retarded time and of its velocity `v` and acceleration `a` at that time. -/
noncomputable def lwElectricField (q : ℝ) (R v a : Space) : Space :=
  (q / (4 * π)) •
    (((1 - v ⬝ᵥ v + R ⬝ᵥ a) / (radius R - R ⬝ᵥ v) ^ 3) • (R - radius R • v)
      - (radius R / (radius R - R ⬝ᵥ v) ^ 2) • a)

/-- The electric field in the usual form, with `n = R/|R|` and `κ = 1 - n·v`: a velocity term that
falls off like `1/|R|²` and an acceleration term that falls off like `1/|R|`. -/
theorem lwElectricField_eq (q : ℝ) {R v a n : Space} {κ : ℝ} (hR : radius R ≠ 0)
    (hn : n = (radius R)⁻¹ • R) (hκ : κ = 1 - n ⬝ᵥ v) (h0 : κ ≠ 0) :
    lwElectricField q R v a
      = (q / (4 * π)) • (((1 - v ⬝ᵥ v) / (κ ^ 3 * radius R ^ 2)) • (n - v)
        + (κ ^ 3 * radius R)⁻¹ • (n ⨯₃ ((n - v) ⨯₃ a))) := by
  have hRn : R = radius R • n := by rw [hn, smul_inv_smul₀ hR]
  have hnn : n ⬝ᵥ n = 1 := by
    rw [hn, smul_dotProduct, dotProduct_smul, ← radiusSq_eq_dotProduct, ← radius_sq,
      smul_eq_mul, smul_eq_mul]
    field_simp
  have hD : radius R - R ⬝ᵥ v = κ * radius R := by
    have h1 : R ⬝ᵥ v = radius R * (n ⬝ᵥ v) := by
      conv_lhs => rw [hRn]
      rw [smul_dotProduct, smul_eq_mul]
    rw [h1, hκ]
    ring
  have hcross : n ⨯₃ ((n - v) ⨯₃ a) = (n ⬝ᵥ a) • (n - v) - κ • a := by
    have e : n ⨯₃ ((n - v) ⨯₃ a) = (n ⬝ᵥ a) • (n - v) - (n ⬝ᵥ (n - v)) • a := by
      rw [cross_cross_eq_smul_sub_smul', dotProduct_comm (n - v) n]
    rw [e, dotProduct_sub, hnn, ← hκ]
  have hRa : R ⬝ᵥ a = radius R * (n ⬝ᵥ a) := by
    conv_lhs => rw [hRn]
    rw [smul_dotProduct, smul_eq_mul]
  have hRv : R - radius R • v = radius R • (n - v) := by
    rw [smul_sub, ← hRn]
  rw [lwElectricField, hD, hRa, hRv, hcross]
  congr 1
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- **The electric field of a moving point charge**, away from its path. -/
theorem electricField_movingPotential (h : SlowerThanLight r β)
    (hx : spatial x ≠ r (x 0)) :
    electricField (movingPotential q r) x
      = lwElectricField q (retardedSeparation r x) (deriv r (retardedTime r x))
          (deriv (deriv r) (retardedTime r x)) := by
  funext i
  have hD := (h.retardedDistance_pos hx).ne'
  have hκ := (h.dopplerFactor_pos hx).ne'
  have hR := (radius_pos (h.retardedSeparation_ne_zero hx)).ne'
  have hDR := h.retardedDistance_eq hx
  have s0 : partialDeriv 0 (retardedTime r) x
      = radius (retardedSeparation r x) / retardedDistance r x := by
    rw [h.partialDeriv_zero_retardedTime hx, hDR]
    field_simp
  have si : partialDeriv i.succ (retardedTime r) x
      = -(retardedSeparation r x i / retardedDistance r x) := by
    rw [h.partialDeriv_succ_retardedTime hx, hDR, retardedDirection, Pi.smul_apply, smul_eq_mul]
    field_simp
  have e1 : spatial (Pi.single (0 : Fin 4) (1 : ℝ)) = 0 := by
    funext j
    simp [Fin.succ_ne_zero]
  have e2 : spatial (Pi.single i.succ (1 : ℝ)) = Pi.single i 1 := by
    funext j
    simp [Pi.single_apply, Fin.succ_inj]
  have e3 : (Pi.single i.succ 1 : FourVector) 0 = 0 := by
    simp [(Fin.succ_ne_zero i).symm]
  simp only [electricField, fieldStrength]
  rw [h.partialDeriv_movingPotential_succ hx, partialDeriv_movingPotential_zero,
    h.partialDeriv_scalar hx, h.partialDeriv_scalar hx, h.partialDeriv_retardedDistance hx,
    h.partialDeriv_retardedDistance hx, s0, si, e1, e2, e3, Pi.single_eq_same, zero_dotProduct,
    single_one_dotProduct]
  simp only [lwElectricField, ← retardedDistance.eq_def, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- **The magnetic field** is `B = n × E`. -/
theorem magneticField_movingPotential (h : SlowerThanLight r β)
    (hx : spatial x ≠ r (x 0)) :
    magneticField (movingPotential q r) x
      = retardedDirection r x ⨯₃ electricField (movingPotential q r) x := by
  have hD := (h.retardedDistance_pos hx).ne'
  have hR := (radius_pos (h.retardedSeparation_ne_zero hx)).ne'
  have hDR := h.retardedDistance_eq hx
  have si : ∀ i : Fin 3, partialDeriv i.succ (retardedTime r) x
      = -(retardedSeparation r x i / retardedDistance r x) := by
    intro i
    rw [h.partialDeriv_succ_retardedTime hx, hDR, retardedDirection, Pi.smul_apply, smul_eq_mul]
    have := (h.dopplerFactor_pos hx).ne'
    field_simp
  have key : ∀ i j : Fin 3, fieldStrength (movingPotential q r) x i.succ j.succ
      = q / (4 * π) / retardedDistance r x ^ 2
          * ((retardedSeparation r x i * deriv r (retardedTime r x) j
              - retardedSeparation r x j * deriv r (retardedTime r x) i)
            * (1 - deriv r (retardedTime r x) ⬝ᵥ deriv r (retardedTime r x)
              + retardedSeparation r x ⬝ᵥ deriv (deriv r) (retardedTime r x))
            / retardedDistance r x
          + (retardedSeparation r x i * deriv (deriv r) (retardedTime r x) j
              - retardedSeparation r x j * deriv (deriv r) (retardedTime r x) i)) := by
    intro i j
    have e2 : ∀ k : Fin 3, spatial (Pi.single k.succ (1 : ℝ)) = Pi.single k 1 := fun k => by
      funext l
      simp [Pi.single_apply, Fin.succ_inj]
    have e3 : ∀ k : Fin 3, (Pi.single k.succ 1 : FourVector) 0 = 0 := fun k => by
      simp [(Fin.succ_ne_zero k).symm]
    simp only [fieldStrength]
    rw [h.partialDeriv_movingPotential_succ hx, h.partialDeriv_movingPotential_succ hx,
      h.partialDeriv_scalar hx, h.partialDeriv_scalar hx, h.partialDeriv_retardedDistance hx,
      h.partialDeriv_retardedDistance hx, si, si, e2, e2, e3, e3, single_one_dotProduct,
      single_one_dotProduct]
    have := Real.pi_pos.ne'
    field_simp
    ring
  have s1 : (1 : Fin 3).succ = 2 := rfl
  have s2 : (2 : Fin 3).succ = 3 := rfl
  have k32 := key 2 1
  have k13 := key 0 2
  have k21 := key 1 0
  rw [s2, s1] at k32
  rw [Fin.succ_zero_eq_one, s2] at k13
  rw [s1, Fin.succ_zero_eq_one] at k21
  rw [electricField_movingPotential h hx]
  funext i
  have := Real.pi_pos.ne'
  fin_cases i <;>
    · simp only [magneticField, k32, k13, k21, cross_apply, retardedDirection, lwElectricField,
        ← retardedDistance.eq_def, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp
      ring

/-- The energy flux of the field: `E × B = |E|² n - (E·n) E`. -/
theorem poyntingVector_movingPotential (h : SlowerThanLight r β)
    (hx : spatial x ≠ r (x 0)) :
    poyntingVector (movingPotential q r) x
      = (electricField (movingPotential q r) x ⬝ᵥ electricField (movingPotential q r) x)
          • retardedDirection r x
        - (electricField (movingPotential q r) x ⬝ᵥ retardedDirection r x)
          • electricField (movingPotential q r) x := by
  have e : poyntingVector (movingPotential q r) x
      = electricField (movingPotential q r) x ⨯₃ magneticField (movingPotential q r) x := by
    rw [cross_apply, poyntingVector]
  rw [e, magneticField_movingPotential h hx, cross_cross_eq_smul_sub_smul',
    dotProduct_comm (retardedDirection r x)]

/-- **Causality**: the fields at an event depend only on the position, velocity and acceleration of
the charge at the retarded time. -/
theorem fields_movingPotential_congr {r' : ℝ → Space} {β' : ℝ} (h : SlowerThanLight r β)
    (h' : SlowerThanLight r' β') (hx : spatial x ≠ r (x 0))
    (h0 : r' (retardedTime r x) = r (retardedTime r x))
    (h1 : deriv r' (retardedTime r x) = deriv r (retardedTime r x))
    (h2 : deriv (deriv r') (retardedTime r x) = deriv (deriv r) (retardedTime r x)) :
    electricField (movingPotential q r') x = electricField (movingPotential q r) x ∧
      magneticField (movingPotential q r') x = magneticField (movingPotential q r) x := by
  have hs : retardedTime r' x = retardedTime r x :=
    h'.retardedTime_eq (by rw [h0]; exact h.retardedTime_spec x)
  have hR : retardedSeparation r' x = retardedSeparation r x := by
    rw [retardedSeparation, retardedSeparation, hs, h0]
  have hx' : spatial x ≠ r' (x 0) := by
    intro heq
    have h3 : retardedTime r' x = x 0 := h'.retardedTime_eq (by simp [heq])
    rw [hs] at h3
    refine h.retardedSeparation_ne_zero hx ?_
    rw [retardedSeparation, h3, ← h3, ← h0, h3, heq, sub_self]
  have hn : retardedDirection r' x = retardedDirection r x := by
    rw [retardedDirection, retardedDirection, hR]
  have hE : electricField (movingPotential q r') x = electricField (movingPotential q r) x := by
    rw [electricField_movingPotential h' hx', electricField_movingPotential h hx, hR, hs, h1, h2]
  exact ⟨hE, by rw [magneticField_movingPotential h' hx', magneticField_movingPotential h hx,
    hn, hE]⟩

/-! ### Smoothness -/

theorem SlowerThanLight.contDiffAt_retardedDistance (h : SlowerThanLight r β) {n : ℕ∞ω}
    (hr : ContDiff ℝ (n + 1) r) (hx : spatial x ≠ r (x 0)) :
    ContDiffAt ℝ n (retardedDistance r) x := by
  have hs : ContDiffAt ℝ n (retardedTime r) x :=
    (h.contDiffAt_retardedTime hr (by simp) hx).of_le le_self_add
  have e : retardedDistance r = fun y => y 0 - retardedTime r y
      - ∑ i : Fin 3, (y i.succ - r (retardedTime r y) i) * deriv r (retardedTime r y) i := by
    funext y
    rw [retardedDistance, h.radius_retardedSeparation]
    simp only [dotProduct, retardedSeparation, Pi.sub_apply, spatial_apply]
  have h0 : ∀ μ : Fin 4, ContDiffAt ℝ n (fun y : FourVector => y μ) x := fun μ =>
    (contDiff_pi.1 contDiff_id μ).contDiffAt
  rw [e]
  refine ((h0 0).sub hs).sub (ContDiffAt.sum fun i _ => ?_)
  refine ((h0 _).sub ?_).mul ?_
  · exact ((contDiff_pi.1 (hr.of_le le_self_add) i).contDiffAt).comp x hs
  · exact ((contDiff_pi.1 hr.deriv' i).contDiffAt).comp x hs

/-- The potential of a charge on a `Cⁿ⁺¹` path is `Cⁿ` away from the path. -/
theorem contDiffAt_movingPotential (h : SlowerThanLight r β) {n : ℕ∞ω}
    (hr : ContDiff ℝ (n + 1) r) (hx : spatial x ≠ r (x 0)) (q : ℝ) :
    ContDiffAt ℝ n (movingPotential q r) x := by
  have hs : ContDiffAt ℝ n (retardedTime r) x :=
    (h.contDiffAt_retardedTime hr (by simp) hx).of_le le_self_add
  have hφ : ContDiffAt ℝ n (fun y => q / (4 * π * retardedDistance r y)) x := by
    simp only [div_eq_mul_inv]
    exact contDiffAt_const.mul ((contDiffAt_const.mul (h.contDiffAt_retardedDistance hr hx)).inv
      (mul_ne_zero (mul_ne_zero four_ne_zero Real.pi_ne_zero) (h.retardedDistance_pos hx).ne'))
  refine contDiffAt_pi.2 fun μ => ?_
  refine Fin.cases ?_ (fun i => ?_) μ
  · simpa only [movingPotential, Fin.cons_zero] using hφ
  · simp only [movingPotential, Fin.cons_succ]
    exact (hφ.mul (((contDiff_pi.1 hr.deriv' i).contDiffAt).comp x hs)).neg

end PhysicsMath.Electromagnetism.MovingCharge
