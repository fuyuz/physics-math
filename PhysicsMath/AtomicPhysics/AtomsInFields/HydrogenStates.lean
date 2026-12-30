module

public import PhysicsMath.Mathematics.PowerExponentialIntegrals
public import PhysicsMath.Mathematics.SolidHarmonicOrthogonality
public import PhysicsMath.Mathematics.SphereMoments
public import PhysicsMath.QuantumMechanics.Hydrogen.ExcitedStates
public import PhysicsMath.QuantumMechanics.ManyElectrons.TwoElectronAtom

/-!
# States of the hydrogen atom in atomic units

Tools for the atom in external fields and for light: in atomic units (`ħ = m = κ = 1`, so
`a₀ = 1`) the Hamiltonian on states `P(x) q(|x|) e^{-β|x|}` with a solid harmonic `P` and a
polynomial `q`, and the integrals of products of coordinates with radial functions.

## Physical assumptions
The hydrogen atom is that of `QuantumMechanics/Hydrogen/` with `ħ = m = κ = 1`
(`atomicHydrogen`), an input; its Hamiltonian describes the system.

## Main results
- `expState`, `hamiltonian_expState`: the states `P(x) q(|x|) e^{-|x|}` and `H` on them
- `hamiltonian_radial_source`: `H (P g) = P k` with `k = -(g'' + (2l+2)/r g')/2 - g/r`
- `integral_coord_sq_radial`: `∫ x_i x_j f(|x|) dx = δ_ij (4π/3) ∫ r⁴ f(r) dr`
- `integral_radial`: `∫ f(|x|) dx = 4π ∫ r² f(r) dr`

## Not covered
Only the states needed for external fields and light: exponential `e^{-|x|}` times a
polynomial in `|x|` and a solid harmonic; no other decay rates for the states.
-/

@[expose] public section

open MeasureTheory MvPolynomial Set Polynomial
open scoped ComplexConjugate InnerProductSpace Real

namespace PhysicsMath.AtomicPhysics.AtomsInFields

open Mathematics QuantumMechanics QuantumMechanics.Hydrogen QuantumMechanics.ManyElectrons

/-- **The hydrogen atom in atomic units**: `H = -Δ/2 - 1/r`. -/
noncomputable abbrev atomicHydrogen : HydrogenAtom := oneElectronAtom 1

theorem atomicHydrogen_coupling_pos : 0 < atomicHydrogen.coupling := one_pos

/-- The solid harmonic `x_j` of degree `1`. -/
theorem isSolidHarmonic_X (j : Fin 3) : IsSolidHarmonic 1 (X j : MvPolynomial (Fin 3) ℂ) := by
  refine ⟨isHomogeneous_X ℂ j, Finset.sum_eq_zero fun i _ => ?_⟩
  rw [pderiv_X]
  by_cases h : j = i
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, map_zero]

theorem polyFun_X (j : Fin 3) (x : ℝ³) : polyFun (X j) x = (x j : ℂ) := by
  rw [polyFun, MvPolynomial.eval_X]

theorem polyFun_one (x : ℝ³) : polyFun 1 x = 1 := by rw [polyFun, map_one]

/-- **The Hamiltonian on `P(x) g(|x|)`**: it is `P(x) k(|x|)` with
`k = -(g'' + (2l+2)/r g')/2 - g/r`. -/
theorem hamiltonian_radial_source {p : MvPolynomial (Fin 3) ℂ} {l : ℕ}
    (hp : IsSolidHarmonic l p) {g g₁ g₂ k : ℝ → ℝ} {C γ : ℝ}
    (hg : IsDecayingProfile g g₁ g₂ C γ) (hk : MemLp (radialFun p k) 2)
    (hode : ∀ r, 0 < r → -(g₂ r + (2 * l + 2) / r * g₁ r) / 2 - g r / r = k r) :
    ∃ h : (memLp_radialFun hp.isHomogeneous hg).toLp _ ∈ atomicHydrogen.hamiltonian.1.domain,
      atomicHydrogen.hamiltonian.1 ⟨_, h⟩ = hk.toLp _ := by
  obtain ⟨hmem, hval⟩ := mem_domain_negLaplacian_radial
    atomicHydrogen.kineticCoeff_pos.le hp hg
  have hdom := (atomicHydrogen.mem_domain_hamiltonian_iff
    ((memLp_radialFun hp.isHomogeneous hg).toLp _)).mpr hmem
  refine ⟨hdom, Lp.ext ?_⟩
  set F := (memLp_radialFun hp.isHomogeneous hg).toLp (radialFun p g) with hF
  have hkin : atomicHydrogen.kinetic ⟨F, hmem⟩ = (-atomicHydrogen.kineticCoeff : ℂ)
      • (memLp_radialLaplacian hp.isHomogeneous hg).toLp _ := hval
  have hc : atomicHydrogen.kineticCoeff = 1 / 2 := by
    simp [HydrogenAtom.kineticCoeff, atomicHydrogen, oneElectronAtom]
  filter_upwards [atomicHydrogen.hamiltonian_apply_ae ⟨F, hdom⟩,
    Lp.coeFn_smul (-atomicHydrogen.kineticCoeff : ℂ)
      ((memLp_radialLaplacian hp.isHomogeneous hg).toLp _),
    (memLp_radialLaplacian hp.isHomogeneous hg).coeFn_toLp,
    (memLp_radialFun hp.isHomogeneous hg).coeFn_toLp, hk.coeFn_toLp,
    volume.ae_ne (0 : ℝ³)] with x h1 h2 h3 h4 h5 hx
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1' : atomicHydrogen.hamiltonian.1 ⟨F, hdom⟩ x
      = atomicHydrogen.kinetic ⟨F, hmem⟩ x
        + (atomicHydrogen.coulombPotential x : ℂ) * F x := h1
  rw [h1', hkin, h2, Pi.smul_apply, h3, h4, h5]
  have e' : -(1 / 2) * (g₂ ‖x‖ + (2 * l + 2) / ‖x‖ * g₁ ‖x‖)
      + atomicHydrogen.coulombPotential x * g ‖x‖ = k ‖x‖ := by
    rw [← hode ‖x‖ hr]
    simp only [HydrogenAtom.coulombPotential, atomicHydrogen, oneElectronAtom]
    ring
  have e'' := congrArg (fun t : ℝ => (t : ℂ)) e'
  push_cast at e''
  rw [radialFun, radialFun, radialLaplacian, smul_eq_mul, hc]
  push_cast
  linear_combination polyFun p x * e''

/-- `∫ x_i x_j f(|x|) dx = δ_ij (4π/3) ∫₀^∞ r⁴ f(r) dr`. -/
theorem integral_coord_sq_radial (i j : Fin 3) {f : ℝ → ℝ}
    (hf : Integrable fun x : ℝ³ => x i * x j * f ‖x‖) :
    ∫ x : ℝ³, x i * x j * f ‖x‖
      = (if i = j then 4 * π / 3 else 0) * ∫ r in Ioi (0 : ℝ), r ^ 4 * f r := by
  have hF : ∀ (r : ℝ) (n : ℝ³), 0 < r → ‖n‖ = 1 →
      (((r • n) i : ℝ) : ℂ) * ((r • n) j : ℝ) = (r : ℂ) ^ 2 * ((n i : ℂ) * (n j)) := by
    intro r n _ _
    simp only [PiLp.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hi : Integrable fun x : ℝ³ => (x i : ℂ) * (x j : ℂ) * (f ‖x‖ : ℂ) := by
    refine (hf.ofReal (𝕜 := ℂ)).congr (Filter.Eventually.of_forall fun x => ?_)
    push_cast
    rfl
  have h := integral_mul_radial (F := fun x : ℝ³ => (x i : ℂ) * (x j : ℂ)) (m := 2) hF
    (h := fun r => (f r : ℂ)) hi
  have h1 : ∫ n, (((WithLp.toLp 2 n : ℝ³) i : ℂ)) * ((WithLp.toLp 2 n : ℝ³) j : ℂ)
      ∂sphereMeasure 3 = ((if i = j then 4 * π / 3 else 0 : ℝ) : ℂ) := by
    rw [← integral_sphereMeasure_mul i j, ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
    push_cast
    rfl
  have h2 : ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (2 + 2) * (f r : ℂ)
      = ((∫ r in Ioi (0 : ℝ), r ^ 4 * f r : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    push_cast
    rfl
  rw [h1, h2] at h
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_mul, mul_comm, ← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  push_cast
  rfl

/-- `∫ f(|x|) dx = 4π ∫₀^∞ r² f(r) dr`. -/
theorem integral_radial (f : ℝ → ℝ) :
    ∫ x : ℝ³, f ‖x‖ = 4 * π * ∫ r in Ioi (0 : ℝ), r ^ 2 * f r := by
  have h := integral_fun_norm_addHaar (volume : Measure ℝ³) f
  rw [finrank_euclideanSpace_fin] at h
  have hb : (volume : Measure ℝ³).real (Metric.ball 0 1) = π * 4 / 3 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [h, hb, nsmul_eq_mul]
  simp only [smul_eq_mul, show 3 - 1 = 2 from rfl]
  push_cast
  ring

/-- `∫₀^∞ rⁿ e^{-a r} dr = n!/a^{n+1}`, with the exponent written as a product. -/
theorem integral_pow_exp {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ n * Real.exp (-a * r) = n.factorial / a ^ (n + 1) := by
  simp only [neg_mul]
  exact integral_Ioi_pow_mul_exp_neg ha n

theorem integrable_pow_exp {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-a * r)) (Ioi 0) := by
  simp only [neg_mul]
  exact integrableOn_pow_mul_exp_neg ha n

/-- `rⁿ e^{-γ r}` is integrable over space. -/
theorem integrable_norm_pow_exp {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    Integrable fun x : ℝ³ => ‖x‖ ^ n * Real.exp (-γ * ‖x‖) := by
  have h := integrable_norm_pow_mul_exp hγ n (m := 0) (Nat.zero_le _)
  simpa using h

/-- `x_i x_j xⁿ e^{-γ r}` is integrable over space. -/
theorem integrable_coord_mul_coord (i j : Fin 3) {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    Integrable fun x : ℝ³ => x i * x j * (‖x‖ ^ n * Real.exp (-γ * ‖x‖)) := by
  refine (integrable_norm_pow_exp hγ (n + 2)).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  have hn : 0 ≤ ‖x‖ ^ n * Real.exp (-γ * ‖x‖) := by positivity
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hn, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (abs_coord_le_norm x i) (abs_coord_le_norm x j)
    (abs_nonneg _) (norm_nonneg _)) hn).trans_eq ?_
  ring

/-! ### States `P(x) q(r) e^{-r}` -/

/-- The radial function `q(r) e^{-r}`. -/
noncomputable def expRadial (q : ℝ[X]) (r : ℝ) : ℝ := q.eval r * Real.exp (-1 * r)

theorem memLp_expState {p : MvPolynomial (Fin 3) ℂ} {l : ℕ} (hp : p.IsHomogeneous l) (q : ℝ[X]) :
    MemLp (radialFun p (expRadial q)) 2 := by
  obtain ⟨A, hg⟩ := exists_isDecayingProfile_polynomial_mul_exp q one_pos
  exact memLp_radialFun hp hg

/-- The state `P(x) q(|x|) e^{-|x|}` for a homogeneous polynomial `P`. -/
noncomputable def expState {p : MvPolynomial (Fin 3) ℂ} {l : ℕ} (hp : p.IsHomogeneous l)
    (q : ℝ[X]) : L²(ℝ³) :=
  (memLp_expState hp q).toLp _

theorem expState_ae {p : MvPolynomial (Fin 3) ℂ} {l : ℕ} (hp : p.IsHomogeneous l) (q : ℝ[X]) :
    expState hp q =ᵐ[volume] radialFun p (expRadial q) :=
  (memLp_expState hp q).coeFn_toLp

/-- `(H - E₁) (P q e^{-r}) = P s e^{-r}` if `s = -q''/2 + q' - (l+1) q'/r + l q/r`, for a solid
harmonic `P` of degree `l`. -/
theorem hamiltonian_expState {p : MvPolynomial (Fin 3) ℂ} {l : ℕ} (hp : IsSolidHarmonic l p)
    (q s : ℝ[X]) (h : ∀ r, 0 < r → -(derivative (derivative q)).eval r / 2 + (derivative q).eval r
      - (l + 1) * (derivative q).eval r / r + l * q.eval r / r = s.eval r) :
    ∃ hd : expState hp.isHomogeneous q ∈ atomicHydrogen.hamiltonian.1.domain,
      atomicHydrogen.hamiltonian.1 ⟨_, hd⟩ - (-(1 / 2) : ℂ) • expState hp.isHomogeneous q
        = expState hp.isHomogeneous s := by
  obtain ⟨A, hg⟩ := exists_isDecayingProfile_polynomial_mul_exp q one_pos
  set k : ℝ → ℝ := fun r => expRadial s r - expRadial q r / 2 with hkdef
  have hk : MemLp (radialFun p k) 2 := by
    have e : radialFun p k = radialFun p (expRadial s)
        - (1 / 2 : ℂ) • radialFun p (expRadial q) := by
      funext x
      simp only [radialFun, hkdef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [e]
    exact (memLp_expState hp.isHomogeneous s).sub
      ((memLp_expState hp.isHomogeneous q).const_smul _)
  obtain ⟨hd, he⟩ := hamiltonian_radial_source hp hg hk fun r hr => by
    have h' := h r hr
    have := hr.ne'
    simp only [hkdef, expRadial, derivative_sub, map_one, one_mul, Polynomial.eval_sub]
    rw [← h']
    field_simp
    ring
  refine ⟨hd, ?_⟩
  refine (congrArg (· - (-(1 / 2) : ℂ) • expState hp.isHomogeneous q) he).trans ?_
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (hk.toLp _) ((-(1 / 2) : ℂ) • expState hp.isHomogeneous q),
    Lp.coeFn_smul (-(1 / 2) : ℂ) (expState hp.isHomogeneous q), hk.coeFn_toLp,
    expState_ae hp.isHomogeneous q, expState_ae hp.isHomogeneous s] with x h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, h5]
  simp only [radialFun, hkdef, smul_eq_mul]
  push_cast
  ring

/-- The inner product of two states of the form `P q e^{-r}`. -/
theorem inner_expState {p p' : MvPolynomial (Fin 3) ℂ} {l l' : ℕ}
    (hp : p.IsHomogeneous l) (hp' : p'.IsHomogeneous l') (q q' : ℝ[X]) :
    ⟪expState hp q, expState hp' q'⟫_ℂ
      = ∫ x : ℝ³, conj (radialFun p (expRadial q) x) * radialFun p' (expRadial q') x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [expState_ae hp q, expState_ae hp' q'] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

end PhysicsMath.AtomicPhysics.AtomsInFields
