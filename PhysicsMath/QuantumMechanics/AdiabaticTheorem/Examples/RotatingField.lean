module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.QuantumMechanics.AdiabaticTheorem.BerryPhase
public import PhysicsMath.QuantumMechanics.Foundations.Examples.SpinHalf

/-!
# A spin 1/2 in a slowly rotating magnetic field

The Hamiltonian `K(s) = (g/2) n(s)·σ` with the unit vector
`n(s) = (sin θ cos 2πs, sin θ sin 2πs, cos θ)`, which goes once around a cone with the half angle
`θ`. It shows that the hypotheses of the adiabatic theorem can be satisfied, and computes Berry's
phase: for the upper level it is `-π (1 - cos θ)`, minus half the solid angle of the cone.

## Physical assumptions
The von Neumann equation with a time-dependent Hamiltonian,
`LinearResponse.IsVonNeumannEvolution`; its unitary propagator is used here. The Hamiltonian
describes the system.

## Main results
- `isGappedEigenvector_upper`, `isGappedEigenvector_lower`: the levels `±g/2`, with the gap `g`
- `berryPhase_upper`, `berryPhase_lower`: Berry's phases `-π (1 ∓ cos θ)`
- `exists_norm_add_le_of_perpendicular`: for `θ = π/2` the state returns with the opposite sign,
  up to the dynamical phase

## References
- M. V. Berry, *Quantal phase factors accompanying adiabatic changes*, Proc. R. Soc. Lond. A
  **392**, 45 (1984)
-/

@[expose] public section

open Set InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.QuantumMechanics.AdiabaticTheorem.RotatingField

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.Foundations.SpinHalf
open PhysicsMath.StatisticalMechanics.LinearResponse PhysicsMath.Mathematics

/-- The phase factor `e^{2πis}` of the azimuth of the field. -/
noncomputable def azimuth (s : ℝ) : ℂ := Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)

theorem conj_azimuth_mul (s : ℝ) : conj (azimuth s) * azimuth s = 1 := by
  rw [Complex.conj_mul', azimuth, Complex.norm_exp_ofReal_mul_I]
  norm_num

theorem hasDerivAt_azimuth (s : ℝ) :
    HasDerivAt azimuth (azimuth s * (2 * Real.pi * Complex.I)) s := by
  have h := ((((hasDerivAt_id s).const_mul (2 * Real.pi)).ofReal_comp).mul_const Complex.I).cexp
  simp only [id_eq, mul_one] at h
  refine h.congr_deriv ?_
  rw [azimuth]
  push_cast
  ring

theorem contDiff_azimuth {n : WithTop ℕ∞} : ContDiff ℝ n azimuth :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp

theorem azimuth_one : azimuth 1 = azimuth 0 := by
  simp [azimuth, Complex.exp_two_pi_mul_I]

/-- The matrix of `(g/2) n(s)·σ`. -/
noncomputable def fieldMatrix (g θ s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (g / 2 : ℂ) • !![(Real.cos θ : ℂ), Real.sin θ * conj (azimuth s);
    Real.sin θ * azimuth s, -(Real.cos θ : ℂ)]

theorem isHermitian_fieldMatrix (g θ s : ℝ) : (fieldMatrix g θ s).IsHermitian := by
  refine Matrix.IsHermitian.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [fieldMatrix, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- The Hamiltonian `(g/2) n(s)·σ` of the spin in the field. -/
noncomputable def hamiltonian (g θ s : ℝ) : Observable Spinor :=
  ⟨op (fieldMatrix g θ s), isSelfAdjoint_op (isHermitian_fieldMatrix g θ s)⟩

/-- The eigenvector `(cos θ/2, e^{iφ} sin θ/2)` of the upper level: the spin along the field. -/
noncomputable def upper (θ s : ℝ) : Spinor :=
  (Real.cos (θ / 2) : ℂ) • !₂[1, 0] + ((Real.sin (θ / 2) : ℂ) * azimuth s) • !₂[0, 1]

/-- The eigenvector `(-sin θ/2, e^{iφ} cos θ/2)` of the lower level: the spin against the field. -/
noncomputable def lower (θ s : ℝ) : Spinor :=
  (-(Real.sin (θ / 2) : ℂ)) • !₂[1, 0] + ((Real.cos (θ / 2) : ℂ) * azimuth s) • !₂[0, 1]

theorem upper_eq (θ s : ℝ) :
    upper θ s = !₂[(Real.cos (θ / 2) : ℂ), Real.sin (θ / 2) * azimuth s] := by
  ext i
  fin_cases i <;> simp [upper]

theorem lower_eq (θ s : ℝ) :
    lower θ s = !₂[-(Real.sin (θ / 2) : ℂ), Real.cos (θ / 2) * azimuth s] := by
  ext i
  fin_cases i <;> simp [lower]

private theorem cos_sq_add_sin_sq_half (θ : ℝ) :
    (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)

private theorem cos_eq_half (θ : ℝ) :
    (Real.cos θ : ℂ) = (Real.cos (θ / 2) : ℂ) ^ 2 - (Real.sin (θ / 2) : ℂ) ^ 2 := by
  have h : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    rw [← Real.cos_two_mul', mul_div_cancel₀ θ two_ne_zero]
  exact_mod_cast h

private theorem sin_eq_half (θ : ℝ) :
    (Real.sin θ : ℂ) = 2 * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) := by
  have h : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ θ two_ne_zero]
  exact_mod_cast h

theorem norm_upper (θ s : ℝ) : ‖upper θ s‖ = 1 := by
  have h : ‖azimuth s‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [upper_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [h, -Complex.ofReal_cos, -Complex.ofReal_sin]

theorem norm_lower (θ s : ℝ) : ‖lower θ s‖ = 1 := by
  have h : ‖azimuth s‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [lower_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [h, -Complex.ofReal_cos, -Complex.ofReal_sin]

theorem hamiltonian_upper (g θ s : ℝ) :
    (hamiltonian g θ s : Spinor →L[ℂ] Spinor) (upper θ s) = ((g / 2 : ℝ) : ℂ) • upper θ s := by
  change op (fieldMatrix g θ s) (upper θ s) = _
  rw [upper_eq, op_apply]
  have h1 := conj_azimuth_mul s
  have h2 := cos_sq_add_sin_sq_half θ
  rw [fieldMatrix, cos_eq_half θ, sin_eq_half θ]
  ext i
  fin_cases i <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination (g / 2 : ℂ) * (Real.cos (θ / 2) : ℂ) * h2
      + (g : ℂ) * (Real.sin (θ / 2) : ℂ) ^ 2 * (Real.cos (θ / 2) : ℂ) * h1
  · linear_combination (g / 2 : ℂ) * (Real.sin (θ / 2) : ℂ) * azimuth s * h2

theorem hamiltonian_lower (g θ s : ℝ) :
    (hamiltonian g θ s : Spinor →L[ℂ] Spinor) (lower θ s) = ((-(g / 2) : ℝ) : ℂ) • lower θ s := by
  change op (fieldMatrix g θ s) (lower θ s) = _
  rw [lower_eq, op_apply]
  have h1 := conj_azimuth_mul s
  have h2 := cos_sq_add_sin_sq_half θ
  rw [fieldMatrix, cos_eq_half θ, sin_eq_half θ]
  ext i
  fin_cases i <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination (g / 2 : ℂ) * (Real.sin (θ / 2) : ℂ) * h2
      + (g : ℂ) * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) ^ 2 * h1
  · linear_combination (-(g / 2 : ℂ)) * (Real.cos (θ / 2) : ℂ) * azimuth s * h2

/-- The two eigenvectors form a basis: a spinor is the sum of its components along them. -/
theorem eq_upper_add_lower (θ s : ℝ) (x : Spinor) :
    x = ⟪upper θ s, x⟫_ℂ • upper θ s + ⟪lower θ s, x⟫_ℂ • lower θ s := by
  have hx : x = !₂[x 0, x 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hx, upper_eq, lower_eq]
  simp only [inner_spinor, map_mul, map_neg, Complex.conj_ofReal]
  have h1 := conj_azimuth_mul s
  have h2 := cos_sq_add_sin_sq_half θ
  ext i
  fin_cases i <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination (-(x 0)) * h2
  · linear_combination (-(x 1) * conj (azimuth s) * azimuth s) * h2 - x 1 * h1

theorem contDiff_hamiltonian (g θ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun s => (hamiltonian g θ s : Spinor →L[ℂ] Spinor) := by
  have hm : ∀ s, fieldMatrix g θ s
      = (g / 2 : ℂ) • !![(Real.cos θ : ℂ), 0; 0, -(Real.cos θ : ℂ)]
        + conj (azimuth s) • (g / 2 : ℂ) • !![0, (Real.sin θ : ℂ); 0, 0]
        + azimuth s • (g / 2 : ℂ) • !![0, 0; (Real.sin θ : ℂ), 0] := by
    intro s
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [fieldMatrix, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring
  have h : ∀ s, (hamiltonian g θ s : Spinor →L[ℂ] Spinor)
      = op ((g / 2 : ℂ) • !![(Real.cos θ : ℂ), 0; 0, -(Real.cos θ : ℂ)])
        + conj (azimuth s) • op ((g / 2 : ℂ) • !![0, (Real.sin θ : ℂ); 0, 0])
        + azimuth s • op ((g / 2 : ℂ) • !![0, 0; (Real.sin θ : ℂ), 0]) := by
    intro s
    change op (fieldMatrix g θ s) = _
    rw [hm s]
    simp only [op, map_add, map_smul]
  simp only [h]
  exact (contDiff_const.add
    ((Complex.conjCLE.contDiff.comp contDiff_azimuth).smul contDiff_const)).add
    (contDiff_azimuth.smul contDiff_const)

theorem contDiff_upper (θ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (upper θ) :=
  contDiff_const.add ((contDiff_const.mul contDiff_azimuth).smul contDiff_const)

theorem contDiff_lower (θ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (lower θ) :=
  contDiff_const.add ((contDiff_const.mul contDiff_azimuth).smul contDiff_const)

variable {g : ℝ}

/-- **The upper level** `g/2` of a spin in a rotating field, with the gap `g`. -/
theorem isGappedEigenvector_upper (hg : 0 < g) (θ : ℝ) :
    IsGappedEigenvector (hamiltonian g θ) (fun _ => g / 2) (upper θ) g where
  contDiff_K := contDiff_hamiltonian g θ
  contDiff_E := contDiff_const
  contDiff_vec := contDiff_upper θ
  norm_vec := norm_upper θ
  gapped s := by
    refine isGappedProjection_rankOne (μ := -(g / 2)) (hamiltonian g θ s).2 (norm_upper θ s)
      (hamiltonian_upper g θ s) (fun x hx => ?_) hg (le_of_eq ?_)
    · rw [eq_upper_add_lower θ s x, hx, zero_smul, zero_add, map_smul, hamiltonian_lower,
        smul_comm]
    · rw [show -(g / 2) - g / 2 = -g by ring, abs_neg, abs_of_pos hg]

/-- **The lower level** `-g/2`, with the gap `g`. -/
theorem isGappedEigenvector_lower (hg : 0 < g) (θ : ℝ) :
    IsGappedEigenvector (hamiltonian g θ) (fun _ => -(g / 2)) (lower θ) g where
  contDiff_K := contDiff_hamiltonian g θ
  contDiff_E := contDiff_const
  contDiff_vec := contDiff_lower θ
  norm_vec := norm_lower θ
  gapped s := by
    refine isGappedProjection_rankOne (μ := g / 2) (hamiltonian g θ s).2 (norm_lower θ s)
      (hamiltonian_lower g θ s) (fun x hx => ?_) hg (le_of_eq ?_)
    · rw [eq_upper_add_lower θ s x, hx, zero_smul, add_zero, map_smul, hamiltonian_upper,
        smul_comm]
    · rw [show g / 2 - -(g / 2) = g by ring, abs_of_pos hg]

/-- Berry's phase of an eigenvector `a |↑⟩ + b e^{2πis} |↓⟩` with constant `a`, `b`. -/
private theorem berryPhase_of_azimuth (a b : ℝ) :
    berryPhase (fun s => (a : ℂ) • (!₂[1, 0] : Spinor) + ((b : ℂ) * azimuth s) • !₂[0, 1]) 1
      = -(2 * Real.pi * b ^ 2) := by
  set n : ℝ → Spinor := fun s =>
    (a : ℂ) • (!₂[1, 0] : Spinor) + ((b : ℂ) * azimuth s) • !₂[0, 1] with hn
  have h : ∀ u, (⟪n u, deriv n u⟫_ℂ).im = 2 * Real.pi * b ^ 2 := by
    intro u
    have hd : HasDerivAt n
        (((b : ℂ) * (azimuth u * (2 * Real.pi * Complex.I))) • !₂[0, 1]) u :=
      (((hasDerivAt_azimuth u).const_mul (b : ℂ)).smul_const _).const_add _
    have h1 : ⟪n u, deriv n u⟫_ℂ
        = (conj (azimuth u) * azimuth u) * ((2 * Real.pi * b ^ 2 : ℝ) * Complex.I) := by
      have h2 : n u = !₂[(a : ℂ), b * azimuth u] := by
        ext i
        fin_cases i <;> simp [hn]
      have h3 : deriv n u = !₂[0, (b : ℂ) * (azimuth u * (2 * Real.pi * Complex.I))] := by
        rw [hd.deriv]
        ext i
        fin_cases i <;> simp
      rw [h2, h3, inner_spinor]
      simp only [map_mul, Complex.conj_ofReal, zero_mul, zero_add]
      push_cast
      ring
    rw [h1, conj_azimuth_mul, one_mul, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  rw [berryPhase]
  simp only [h]
  rw [intervalIntegral.integral_const, sub_zero, one_smul]

/-- **Berry's phase of the upper level** is `-π (1 - cos θ)`: minus half the solid angle of the
cone. -/
theorem berryPhase_upper (θ : ℝ) : berryPhase (upper θ) 1 = -(Real.pi * (1 - Real.cos θ)) := by
  have h : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    rw [← Real.cos_two_mul_eq_one_sub, mul_div_cancel₀ θ two_ne_zero]
  rw [h, show upper θ = fun s => (Real.cos (θ / 2) : ℂ) • (!₂[1, 0] : Spinor)
    + ((Real.sin (θ / 2) : ℂ) * azimuth s) • !₂[0, 1] from rfl, berryPhase_of_azimuth]
  ring

/-- **Berry's phase of the lower level** is `-π (1 + cos θ)`, which is `π (1 - cos θ)` up to a
multiple of `2π`. -/
theorem berryPhase_lower (θ : ℝ) : berryPhase (lower θ) 1 = -(Real.pi * (1 + Real.cos θ)) := by
  have h : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul, mul_div_cancel₀ θ two_ne_zero]
  rw [h, show lower θ = fun s => ((-Real.sin (θ / 2) : ℝ) : ℂ) • (!₂[1, 0] : Spinor)
    + ((Real.cos (θ / 2) : ℂ) * azimuth s) • !₂[0, 1] by
      funext s
      rw [Complex.ofReal_neg]
      rfl, berryPhase_of_azimuth]
  ring

/-- **The change of sign**: in a field that rotates once in a plane (`θ = π/2`), the state that
starts along the field comes back as minus itself, up to the dynamical phase and an error of order
`ħ / T`. -/
theorem exists_norm_add_le_of_perpendicular (hg : 0 < g) :
    ∃ C, 0 ≤ C ∧ ∀ ħ T : ℝ, 0 < ħ → 0 < T →
      ‖propagator ħ (slowHamiltonian (hamiltonian g (Real.pi / 2)) T) T (upper (Real.pi / 2) 0)
        + Complex.exp (-(Complex.I / ħ) * (g / 2 * T : ℝ)) • upper (Real.pi / 2) 0‖
      ≤ C * ħ / T := by
  obtain ⟨C, hC0, hC⟩ := (isGappedEigenvector_upper hg (Real.pi / 2)).exists_norm_sub_le
  refine ⟨C, hC0, fun ħ T hħ hT => ?_⟩
  have h := hC ħ T hħ hT T (right_mem_Icc.mpr hT.le)
  have h1 : upper (Real.pi / 2) 1 = upper (Real.pi / 2) 0 := by
    rw [upper, upper, azimuth_one]
  have h2 : adiabaticPhase (fun _ => g / 2) (upper (Real.pi / 2)) ħ T T
      = -Complex.exp (-(Complex.I / ħ) * (g / 2 * T : ℝ)) := by
    have h3 : Complex.exp (Complex.I * (-Real.pi : ℝ)) = -1 := by
      rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg, mul_comm, Complex.exp_pi_mul_I,
        inv_neg_one]
    rw [adiabaticPhase, div_self hT.ne', berryPhase_upper, Real.cos_pi_div_two, sub_zero,
      mul_one, h3, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm T,
      mul_neg_one]
  rwa [div_self hT.ne', h1, h2, neg_smul, sub_neg_eq_add] at h

end PhysicsMath.QuantumMechanics.AdiabaticTheorem.RotatingField
