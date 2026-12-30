module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.Matrix.Notation
public import PhysicsMath.Optics.Interfaces.Fresnel

/-!
# Waves in a stack of layers

Plane layers of linear media lie between two half spaces. In each region the field is the sum of
a wave with wave vector `(q, 0, p)` and a wave with wave vector `(q, 0, -p)`, with the common
frequency `ω` and wave number `q` along the layers; `p` is real or imaginary. The postulate
`SolvesInterface` at every interface, translated to the position of the interface, holds exactly
if the pair `(u, v)` of the tangential components is continuous: `(E_y, -H_x)` for the `s`
polarization and `(H_y, E_x)` for the `p` polarization. Across a layer of thickness `d` the pair
changes by the matrix `[[cos φ, -i sin φ/Y], [-i Y sin φ, cos φ]]` with `φ = p d` and the
admittance `Y = p/(ωμ)` (`s`) or `Y = p/(ωε)` (`p`). So a stack has the product of the matrices.

## Physical assumptions
- `SolvesInterface` of `Interfaces/Postulates.lean` at every interface.
- The fields are plane waves of the frequency `ω` with the wave number `q` along the layers, and
  `p ≠ 0` in every region (no grazing wave).

## Main results
- `interfaceAt_iff_state`: the postulate at an interface ⟺ `(u, v)` is continuous there
- `state_eq_layerMatrix_mulVec`, `det_layerMatrix`: the transfer matrix of one layer
- `joins_iff_state`: the transfer matrix of a stack is the product of those of its layers

## Not covered
Absorbing or dispersive media, grazing waves, layers whose boundaries are not parallel planes.

## References
- M. Born, E. Wolf, *Principles of Optics*
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Optics.Interfaces
open scoped Matrix

namespace PhysicsMath.Optics.Layers

/-- The polarization: `s` (TE, `E` along the layers) or `p` (TM, `H` along the layers). -/
inductive Polarization
  /-- Transverse electric. -/
  | s
  /-- Transverse magnetic. -/
  | p

/-- A homogeneous region for waves of frequency `ω` with wave number `q` along the layers: the
medium and the normal component `p` of the wave vector, real or imaginary. -/
structure Region (ω q : ℝ) where
  /-- The medium. -/
  M : Medium
  /-- The normal component of the wave vector. -/
  p : ℂ
  /-- No grazing wave. -/
  p_ne_zero : p ≠ 0
  /-- `q² + p² = εμω²`. -/
  dispersion : (q : ℂ) ^ 2 + p ^ 2 = M.ε * M.μ * ω ^ 2

/-- A layer of thickness `d`. -/
structure Layer (ω q : ℝ) extends Region ω q where
  /-- The thickness. -/
  d : ℝ

variable {ω q : ℝ}

/-- The admittance `Y = p/(ωμ)` for `s` and `Y = p/(ωε)` for `p`. -/
noncomputable def admittance (σ : Polarization) (R : Region ω q) : ℂ :=
  match σ with
  | .s => R.p / (ω * R.M.μ)
  | .p => R.p / (ω * R.M.ε)

theorem admittance_ne_zero (hω : ω ≠ 0) (σ : Polarization) (R : Region ω q) :
    admittance σ R ≠ 0 := by
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  cases σ
  · exact div_ne_zero R.p_ne_zero (mul_ne_zero hω' (ofReal_ne_zero.2 R.M.μ_pos.ne'))
  · exact div_ne_zero R.p_ne_zero (mul_ne_zero hω' (ofReal_ne_zero.2 R.M.ε_pos.ne'))

/-- The wave with wave vector `(q, 0, k₂)` of the polarization `σ` and the amplitude `a` of
`E_y` (`s`) or `H_y` (`p`). -/
noncomputable def wave (σ : Polarization) (R : Region ω q) (k₂ a : ℂ) : Wave :=
  match σ with
  | .s => polarizedWave R.M q k₂ ω a 0
  | .p => polarizedWave R.M q k₂ ω 0 a

theorem isIn_wave (hω : ω ≠ 0) (σ : Polarization) (R : Region ω q) {k₂ : ℂ}
    (hk : k₂ ^ 2 = R.p ^ 2) (a : ℂ) : (wave σ R k₂ a).IsIn R.M := by
  have h : (q : ℂ) ^ 2 + k₂ ^ 2 = R.M.ε * R.M.μ * ω ^ 2 := by rw [hk, R.dispersion]
  cases σ <;> exact isIn_polarizedWave R.M hω h _ _

/-- The electric field in a region: the wave going up with amplitude `c.1` and the wave going
down with amplitude `c.2`. -/
noncomputable def fieldE (σ : Polarization) (R : Region ω q) (c : ℂ × ℂ) : VectorField ℂ :=
  (wave σ R R.p c.1).E + (wave σ R (-R.p) c.2).E

/-- The magnetic field in a region. -/
noncomputable def fieldB (σ : Polarization) (R : Region ω q) (c : ℂ × ℂ) : VectorField ℂ :=
  (wave σ R R.p c.1).B + (wave σ R (-R.p) c.2).B

/-- A field moved so that the plane `z = z₀` comes to `z = 0`. -/
def shift (z₀ : ℝ) (F : VectorField ℂ) : VectorField ℂ :=
  fun x => F (x + Pi.single 3 z₀)

/-- The amplitudes referred to the plane `z`: `(c₁ e^{ipz}, c₂ e^{-ipz})`. -/
noncomputable def moved (R : Region ω q) (z : ℝ) (c : ℂ × ℂ) : ℂ × ℂ :=
  (c.1 * exp (I * R.p * z), c.2 * exp (-(I * R.p * z)))

theorem planeWave_add_single (k : Fin 3 → ℂ) (ω z : ℝ) (e : Fin 3 → ℂ) (x : FourVector) :
    planeWave k ω e (x + Pi.single 3 z)
      = planeWave k ω (fun i => e i * exp (I * k 2 * z)) x := by
  funext i
  simp only [planeWave, phase, map_add, exp_add]
  rw [show phaseExponent k ω (Pi.single 3 z) = I * k 2 * z by
    rw [phaseExponent_apply]; simp [mul_assoc]]
  ring

theorem shift_wave (σ : Polarization) (R : Region ω q) (k₂ a : ℂ) (z : ℝ) :
    shift z (wave σ R k₂ a).E = (wave σ R k₂ (a * exp (I * k₂ * z))).E ∧
      shift z (wave σ R k₂ a).B = (wave σ R k₂ (a * exp (I * k₂ * z))).B := by
  have hk : (wave σ R k₂ a).k = ![(q : ℂ), 0, k₂] := by cases σ <;> rfl
  have hk' : (wave σ R k₂ (a * exp (I * k₂ * z))).k = ![(q : ℂ), 0, k₂] := by cases σ <;> rfl
  have hω : (wave σ R k₂ a).ω = ω := by cases σ <;> rfl
  have hω' : (wave σ R k₂ (a * exp (I * k₂ * z))).ω = ω := by cases σ <;> rfl
  have he : (wave σ R k₂ (a * exp (I * k₂ * z))).e
      = fun i => (wave σ R k₂ a).e i * exp (I * k₂ * z) := by
    funext i
    cases σ <;> fin_cases i <;> simp [wave, polarizedWave] <;> ring
  have hb : (wave σ R k₂ (a * exp (I * k₂ * z))).b
      = fun i => (wave σ R k₂ a).b i * exp (I * k₂ * z) := by
    funext i
    cases σ <;> fin_cases i <;> simp [wave, polarizedWave] <;> ring
  constructor
  all_goals
    funext x
    simp only [shift, Wave.E, Wave.B, hk, hk', hω, hω', he, hb]
    exact planeWave_add_single _ _ _ _ _

theorem shift_fieldE (σ : Polarization) (R : Region ω q) (c : ℂ × ℂ) (z : ℝ) :
    shift z (fieldE σ R c) = fieldE σ R (moved R z c) := by
  have h2 : I * (-R.p) * z = -(I * R.p * z) := by ring
  unfold fieldE moved
  rw [← h2, ← (shift_wave σ R R.p c.1 z).1, ← (shift_wave σ R (-R.p) c.2 z).1]
  rfl

theorem shift_fieldB (σ : Polarization) (R : Region ω q) (c : ℂ × ℂ) (z : ℝ) :
    shift z (fieldB σ R c) = fieldB σ R (moved R z c) := by
  have h2 : I * (-R.p) * z = -(I * R.p * z) := by ring
  unfold fieldB moved
  rw [← h2, ← (shift_wave σ R R.p c.1 z).2, ← (shift_wave σ R (-R.p) c.2 z).2]
  rfl

/-- The pair `(u, v)` of tangential components at the plane `z`: `u = E_y` or `H_y`, the sum of
the two waves, and `v = -H_x` or `E_x`, which is `Y` times their difference. -/
noncomputable def state (σ : Polarization) (R : Region ω q) (c : ℂ × ℂ) (z : ℝ) : Fin 2 → ℂ :=
  ![(moved R z c).1 + (moved R z c).2, admittance σ R * ((moved R z c).1 - (moved R z c).2)]

theorem state_moved (σ : Polarization) (R : Region ω q) (c : ℂ × ℂ) (z : ℝ) :
    state σ R (moved R z c) 0 = state σ R c z := by
  simp [state, moved]

/-- **The postulate at the interface `z`** between the region `R` below and `R'` above, with the
amplitudes `c` and `c'`. -/
def InterfaceAt (σ : Polarization) (z : ℝ) (R : Region ω q) (c : ℂ × ℂ) (R' : Region ω q)
    (c' : ℂ × ℂ) : Prop :=
  SolvesInterface R.M R'.M (shift z (fieldE σ R c)) (shift z (fieldB σ R c))
    (shift z (fieldE σ R' c')) (shift z (fieldB σ R' c'))

private theorem contDiff_field (σ : Polarization) (R : Region ω q) (c : ℂ × ℂ) :
    ContDiff ℝ 1 (fieldE σ R c) ∧ ContDiff ℝ 1 (fieldB σ R c) :=
  ⟨(contDiff_planeWave _ _ _).add (contDiff_planeWave _ _ _),
    (contDiff_planeWave _ _ _).add (contDiff_planeWave _ _ _)⟩

/-- The fields in a region solve Maxwell's equations in its medium everywhere. -/
theorem maxwellAt_field (hω : ω ≠ 0) (σ : Polarization) (R : Region ω q) (c : ℂ × ℂ)
    (x : FourVector) : MaxwellAt R.M (fieldE σ R c) (fieldB σ R c) x := by
  have hd : ∀ (k : Fin 3 → ℂ) (w : ℝ) (a : Fin 3 → ℂ), Differentiable ℝ (planeWave k w a) :=
    fun k w a => (contDiff_planeWave k w a (n := 1)).differentiable one_ne_zero
  have h : ∀ (k₂ a : ℂ), k₂ ^ 2 = R.p ^ 2 →
      MaxwellAt R.M (wave σ R k₂ a).E (wave σ R k₂ a).B x := fun k₂ a hk =>
    (maxwellAt_planeWave_iff _ _ _ _ _ _).2 (isIn_wave hω σ R hk a).toIsWave
  exact (h _ _ rfl).add (h _ _ (neg_sq _)) (hd _ _ _) (hd _ _ _) (hd _ _ _) (hd _ _ _)

private theorem field_apply (σ : Polarization) (R : Region ω q) (c : ℂ × ℂ) {x : FourVector}
    (hx : x 3 = 0) (i : Fin 3) :
    fieldE σ R c x i = ((wave σ R R.p c.1).e i + (wave σ R (-R.p) c.2).e i)
        * exp (I * (q * x 1 - ω * x 0)) ∧
      fieldB σ R c x i = ((wave σ R R.p c.1).b i + (wave σ R (-R.p) c.2).b i)
        * exp (I * (q * x 1 - ω * x 0)) := by
  have hph : ∀ k₂ a, phase (wave σ R k₂ a).k (wave σ R k₂ a).ω x
      = exp (I * (q * x 1 - ω * x 0)) := by
    intro k₂ a
    have hk : (wave σ R k₂ a).k = ![(q : ℂ), 0, k₂] := by cases σ <;> rfl
    have hω : (wave σ R k₂ a).ω = ω := by cases σ <;> rfl
    rw [phase, phaseExponent_apply, hk, hω, hx]
    simp
  simp only [fieldE, fieldB, Wave.E, Wave.B, Pi.add_apply, planeWave, hph, add_mul, and_self]

/-- At the plane `z = 0` the postulate is the continuity of the pair `(u, v)`. -/
private theorem solvesInterface_field_iff (hω : ω ≠ 0) (σ : Polarization) (R R' : Region ω q)
    (c c' : ℂ × ℂ) :
    SolvesInterface R.M R'.M (fieldE σ R c) (fieldB σ R c) (fieldE σ R' c') (fieldB σ R' c')
      ↔ state σ R c 0 = state σ R' c' 0 := by
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  have hsmul : ∀ (M : Medium) (z : ℂ), M.μ⁻¹ • z = z / M.μ := by
    intro M z
    rw [real_smul, ofReal_inv, div_eq_inv_mul]
  have hstate : state σ R c 0 = state σ R' c' 0 ↔
      c.1 + c.2 = c'.1 + c'.2 ∧
        admittance σ R * (c.1 - c.2) = admittance σ R' * (c'.1 - c'.2) := by
    simp [state, moved]
  have htang : ∀ x : FourVector, x 3 = 0 →
      (((fieldE σ R c x 0 = fieldE σ R' c' x 0 ∧ fieldE σ R c x 1 = fieldE σ R' c' x 1) ∧
        (R.M.μ⁻¹ • fieldB σ R c x 0 = R'.M.μ⁻¹ • fieldB σ R' c' x 0 ∧
          R.M.μ⁻¹ • fieldB σ R c x 1 = R'.M.μ⁻¹ • fieldB σ R' c' x 1)) ↔
      (c.1 + c.2 = c'.1 + c'.2 ∧
        admittance σ R * (c.1 - c.2) = admittance σ R' * (c'.1 - c'.2))) := by
    intro x hx
    have hE := fun (S : Region ω q) (b : ℂ × ℂ) i => (field_apply σ S b hx i).1
    have hB := fun (S : Region ω q) (b : ℂ × ℂ) i => (field_apply σ S b hx i).2
    simp only [hE, hB, hsmul]
    have he : exp (I * (q * x 1 - ω * x 0)) ≠ 0 := exp_ne_zero _
    have hμ : ∀ M : Medium, (M.μ : ℂ) ≠ 0 := fun M => ofReal_ne_zero.2 M.μ_pos.ne'
    have hε : ∀ M : Medium, (M.ε : ℂ) ≠ 0 := fun M => ofReal_ne_zero.2 M.ε_pos.ne'
    cases σ
    · have h0 : ∀ (S : Region ω q) (b : ℂ × ℂ), (wave .s S S.p b.1).e 0
          + (wave .s S (-S.p) b.2).e 0 = 0 := by simp [wave, polarizedWave]
      have h1 : ∀ (S : Region ω q) (b : ℂ × ℂ), (wave .s S S.p b.1).e 1
          + (wave .s S (-S.p) b.2).e 1 = b.1 + b.2 := by simp [wave, polarizedWave]
      have h2 : ∀ (S : Region ω q) (b : ℂ × ℂ), ((wave .s S S.p b.1).b 0
          + (wave .s S (-S.p) b.2).b 0) * exp (I * (q * x 1 - ω * x 0)) / S.M.μ
          = -(admittance .s S * (b.1 - b.2)) * exp (I * (q * x 1 - ω * x 0)) := by
        intro S b
        have := hμ S.M
        simp [wave, polarizedWave, admittance]
        field_simp
        ring
      have h3 : ∀ (S : Region ω q) (b : ℂ × ℂ), (wave .s S S.p b.1).b 1
          + (wave .s S (-S.p) b.2).b 1 = 0 := by simp [wave, polarizedWave]
      simp only [h0, h1, h2, h3, zero_mul, zero_div, true_and, and_true,
        mul_left_inj' he, neg_inj]
    · have h0 : ∀ (S : Region ω q) (b : ℂ × ℂ), (wave .p S S.p b.1).e 0
          + (wave .p S (-S.p) b.2).e 0 = admittance .p S * (b.1 - b.2) := by
        intro S b
        have := hε S.M
        simp [wave, polarizedWave, admittance]
        field_simp
        ring
      have h1 : ∀ (S : Region ω q) (b : ℂ × ℂ), (wave .p S S.p b.1).e 1
          + (wave .p S (-S.p) b.2).e 1 = 0 := by simp [wave, polarizedWave]
      have h2 : ∀ (S : Region ω q) (b : ℂ × ℂ), (wave .p S S.p b.1).b 0
          + (wave .p S (-S.p) b.2).b 0 = 0 := by simp [wave, polarizedWave]
      have h3 : ∀ (S : Region ω q) (b : ℂ × ℂ), ((wave .p S S.p b.1).b 1
          + (wave .p S (-S.p) b.2).b 1) * exp (I * (q * x 1 - ω * x 0)) / S.M.μ
          = (b.1 + b.2) * exp (I * (q * x 1 - ω * x 0)) := by
        intro S b
        have := hμ S.M
        simp [wave, polarizedWave]
        field_simp
      simp only [h0, h1, h2, h3, zero_mul, zero_div, true_and, and_true,
        mul_left_inj' he]
      exact and_comm
  rw [hstate]
  constructor
  · intro h
    exact (htang 0 rfl).1 ⟨h.tangential_E 0 rfl, h.tangential_H 0 rfl⟩
  · intro h
    exact ⟨(contDiff_field σ R c).1, (contDiff_field σ R c).2, (contDiff_field σ R' c').1,
      (contDiff_field σ R' c').2, fun x _ => maxwellAt_field hω σ R c x,
      fun x _ => maxwellAt_field hω σ R' c' x, fun x hx => ((htang x hx).2 h).1,
      fun x hx => ((htang x hx).2 h).2⟩

/-- **The boundary conditions**: the postulate holds at the interface `z` exactly if the pair
`(u, v)` is continuous there. -/
theorem interfaceAt_iff_state (hω : ω ≠ 0) {σ : Polarization} {z : ℝ} {R R' : Region ω q}
    {c c' : ℂ × ℂ} : InterfaceAt σ z R c R' c' ↔ state σ R c z = state σ R' c' z := by
  rw [InterfaceAt, shift_fieldE, shift_fieldB, shift_fieldE, shift_fieldB,
    solvesInterface_field_iff hω, state_moved, state_moved]

/-- The transfer matrix `[[cos φ, -i sin φ/Y], [-i Y sin φ, cos φ]]`. -/
noncomputable def transferMatrix (φ Y : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![cos φ, -(I * sin φ / Y); -(I * Y * sin φ), cos φ]

/-- The transfer matrix of a layer, with the phase `φ = p d`. -/
noncomputable def layerMatrix (σ : Polarization) (L : Layer ω q) : Matrix (Fin 2) (Fin 2) ℂ :=
  transferMatrix (L.p * L.d) (admittance σ L.toRegion)

theorem det_transferMatrix {Y : ℂ} (hY : Y ≠ 0) (φ : ℂ) : (transferMatrix φ Y).det = 1 := by
  rw [transferMatrix, Matrix.det_fin_two_of]
  have h := sin_sq_add_cos_sq φ
  field_simp
  rw [I_sq]
  linear_combination h

/-- The transfer matrix of a layer has determinant `1`. -/
theorem det_layerMatrix (hω : ω ≠ 0) (σ : Polarization) (L : Layer ω q) :
    (layerMatrix σ L).det = 1 :=
  det_transferMatrix (admittance_ne_zero hω σ _) _

/-- Across a layer the pair `(u, v)` changes by the transfer matrix. -/
theorem state_eq_layerMatrix_mulVec (hω : ω ≠ 0) (σ : Polarization) (L : Layer ω q)
    (c : ℂ × ℂ) (z : ℝ) :
    state σ L.toRegion c z = layerMatrix σ L *ᵥ state σ L.toRegion c (z + L.d) := by
  have hY := admittance_ne_zero hω σ L.toRegion
  have h1 : exp (I * L.p * (z + L.d : ℝ)) = exp (I * L.p * z) * exp (L.p * L.d * I) := by
    rw [← exp_add]
    push_cast
    ring_nf
  have h2 : exp (-(I * L.p * (z + L.d : ℝ)))
      = exp (-(I * L.p * z)) * exp (-(L.p * L.d) * I) := by
    rw [← exp_add]
    push_cast
    ring_nf
  have h3 : exp (L.p * L.d * I) * exp (-(L.p * L.d) * I) = 1 := by
    rw [← exp_add]
    ring_nf
    exact exp_zero
  have hcos : cos (L.p * L.d) = (exp (L.p * L.d * I) + exp (-(L.p * L.d) * I)) / 2 := by
    rw [← two_cos, mul_div_cancel_left₀ _ two_ne_zero]
  have hsin : sin (L.p * L.d)
      = (exp (-(L.p * L.d) * I) - exp (L.p * L.d * I)) * I / 2 := by
    rw [← two_sin, mul_div_cancel_left₀ _ two_ne_zero]
  generalize exp (L.p * L.d * I) = E at h1 h3 hcos hsin
  generalize exp (-(L.p * L.d) * I) = F at h2 h3 hcos hsin
  funext i
  fin_cases i
  all_goals
    simp only [state, moved, layerMatrix, transferMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, h1, h2, hcos, hsin]
    field_simp
    simp only [I_sq]
  · linear_combination (-2 * (c.1 * exp (I * L.p * z) + c.2 * exp (-(I * L.p * z)))) * h3
  · linear_combination (-2 * (c.1 * exp (I * L.p * z) - c.2 * exp (-(I * L.p * z)))) * h3

/-- Every pair `(u, v)` belongs to amplitudes in a region. -/
theorem exists_state_eq (hω : ω ≠ 0) (σ : Polarization) (R : Region ω q) (w : Fin 2 → ℂ)
    (z : ℝ) : ∃ c, state σ R c z = w := by
  have hY := admittance_ne_zero hω σ R
  refine ⟨((w 0 + w 1 / admittance σ R) / 2 * exp (-(I * R.p * z)),
    (w 0 - w 1 / admittance σ R) / 2 * exp (I * R.p * z)), ?_⟩
  have h : exp (-(I * R.p * z)) * exp (I * R.p * z) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  funext i
  fin_cases i <;> simp only [state, moved, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · linear_combination (w 0) * h
  · have e : admittance σ R * (w 1 / admittance σ R) = w 1 := mul_div_cancel₀ _ hY
    linear_combination (admittance σ R * (w 1 / admittance σ R)) * h + e

/-- **A field in a stack**: the region `R` below the plane `z` with the amplitudes `c`, then the
layers `l` from bottom to top, each with some amplitudes, and on top of them the region `S` with
the amplitudes `b`; the postulate holds at every interface. -/
def Joins (σ : Polarization) : ℝ → Region ω q → ℂ × ℂ → List (Layer ω q) → Region ω q → ℂ × ℂ →
    Prop
  | z, R, c, [], S, b => InterfaceAt σ z R c S b
  | z, R, c, L :: l, S, b =>
    ∃ a, InterfaceAt σ z R c L.toRegion a ∧ Joins σ (z + L.d) L.toRegion a l S b

/-- The total thickness of the layers. -/
def depth (l : List (Layer ω q)) : ℝ :=
  (l.map Layer.d).sum

/-- The transfer matrix of a stack: the product of the matrices of the layers. -/
noncomputable def stackMatrix (σ : Polarization) (l : List (Layer ω q)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (l.map (layerMatrix σ)).prod

/-- **The transfer matrix of a stack**: there are fields in the layers that satisfy the postulate
at every interface exactly if the pairs `(u, v)` below and above the stack are related by the
product of the matrices of the layers. -/
theorem joins_iff_state (hω : ω ≠ 0) (σ : Polarization) (l : List (Layer ω q)) (z : ℝ)
    (R S : Region ω q) (c b : ℂ × ℂ) :
    Joins σ z R c l S b ↔ state σ R c z = stackMatrix σ l *ᵥ state σ S b (z + depth l) := by
  induction l generalizing z R c with
  | nil => simp [Joins, stackMatrix, depth, interfaceAt_iff_state hω]
  | cons L l ih =>
    have hd : z + depth (L :: l) = z + L.d + depth l := by
      simp [depth, add_assoc]
    have hm : stackMatrix σ (L :: l) = layerMatrix σ L * stackMatrix σ l := by
      simp [stackMatrix]
    rw [hd, hm, ← Matrix.mulVec_mulVec, Joins]
    constructor
    · rintro ⟨a, h1, h2⟩
      rw [(interfaceAt_iff_state hω).1 h1, state_eq_layerMatrix_mulVec hω σ L a z,
        (ih _ _ _).1 h2]
    · intro h
      obtain ⟨a, ha⟩ := exists_state_eq hω σ L.toRegion
        (stackMatrix σ l *ᵥ state σ S b (z + L.d + depth l)) (z + L.d)
      refine ⟨a, (interfaceAt_iff_state hω).2 ?_, (ih _ _ _).2 ha⟩
      rw [h, state_eq_layerMatrix_mulVec hω σ L a z, ha]

end PhysicsMath.Optics.Layers
