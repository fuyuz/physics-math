module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.OperatorExponential
public import PhysicsMath.StatisticalMechanics.QuantumTransport.FreeFermions

/-!
# The linear response of independent electrons to a static potential

Independent electrons with the one-particle Hamiltonian `h`, a Hermitian matrix on a finite set of
sites, in the grand canonical state of temperature `1/β` and chemical potential `μ`, have the
one-particle density matrix

`ρ = (1 + e^{β(h - μ)})⁻¹`, `ρ_xy = ⟨c†_y c_x⟩`.

For a perturbation `λV` of `h`, in the eigenbasis `φ_i` of `h` with the energies `ε_i`,

`dρ_ij/dλ = V_ij (f_i - f_j)/(ε_i - ε_j)` (`f'(ε_i)` if `ε_i = ε_j`),

with `f_i = 1/(e^{β(ε_i - μ)} + 1)`. A potential at the site `x` changes the density at `y` by
`-χ_xy` per unit of its strength, with the **static susceptibility**

`χ_xy = ∑_ij (f_i - f_j)/(ε_j - ε_i) φ̄_i(x) φ_j(x) φ_i(y) φ̄_j(y)`,

a real symmetric positive semidefinite matrix.

## Physical assumptions
- The electrons do not interact with each other; `h` is an input that describes the system.
- Their state is the grand canonical one, the state of independent fermions with Fermi's
  occupations (`StatisticalMechanics/QuantumTransport/FreeFermions.lean`).
- The susceptibility is that of one spin state; the two spins of an electron count twice.

## Main definitions
- `densityMatrix β μ h`, `fermiSlope β μ a b`, `susceptibility β μ hh`

## Main results
- `trace_fermionState_densityMatrix`: `ρ_xy` is the mean of `c†_y c_x`
- `hasDerivAt_densityMatrix`: **the response in the eigenbasis**
- `hasDerivAt_density`: **a potential at `x` changes the density at `y` by `-χ_xy`**
- `posSemidef_susceptibility`, `susceptibility_comm`

## Not covered
The response to time-dependent perturbations, higher orders, interacting electrons, and the
thermodynamic limit of a finite lattice. That `-χ_xy` is the mixed second derivative of the
grand potential with respect to the potentials at `x` and `y` is not proven here.

## References
- J. Lindhard, Mat. Fys. Medd. Dan. Vid. Selsk. **28**, no. 8 (1954)
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 17
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.ElectronResponse

open Matrix Finset NormedSpace
open PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.QuantumTransport
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {m : Type*} [Fintype m] [DecidableEq m] {h V : Matrix m m ℂ} {β μ : ℝ}

/-- **The one-particle density matrix** `(1 + e^{β(h - μ)})⁻¹`. -/
noncomputable def densityMatrix (β μ : ℝ) (h : Matrix m m ℂ) : Matrix m m ℂ :=
  (1 + exp (β • (h - μ • 1)))⁻¹

/-- The difference quotient `(f(a) - f(b))/(a - b)` of Fermi's function `f(ε) = 1/(e^{β(ε-μ)}+1)`,
and its derivative for `a = b`. -/
noncomputable def fermiSlope (β μ a b : ℝ) : ℝ :=
  if a = b then -β * fermiWeight (β * (a - μ))
  else (fermi (β * (a - μ)) - fermi (β * (b - μ))) / (a - b)

theorem fermiSlope_comm (β μ a b : ℝ) : fermiSlope β μ a b = fermiSlope β μ b a := by
  rcases eq_or_ne a b with rfl | hab
  · rfl
  rw [fermiSlope, fermiSlope, ite_eq_right hab, ite_eq_right hab.symm, ← neg_sub
    (fermi (β * (b - μ))), ← neg_sub b a, neg_div_neg_eq]

/-- Fermi's function decreases. -/
theorem fermiSlope_nonpos (hβ : 0 ≤ β) (μ a b : ℝ) : fermiSlope β μ a b ≤ 0 := by
  have hanti : Antitone fermi := fun x y hxy => by
    unfold fermi
    exact inv_anti₀ (add_pos (Real.exp_pos _) one_pos)
      (add_le_add (Real.exp_le_exp.2 hxy) le_rfl)
  have key : ∀ a b : ℝ, b < a → fermiSlope β μ a b ≤ 0 := fun a b hab => by
    rw [fermiSlope, ite_eq_right hab.ne']
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hanti
      (mul_le_mul_of_nonneg_left (by linarith) hβ))) (sub_nonneg.2 hab.le)
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [fermiSlope_comm]
    exact key b a hab
  · rw [fermiSlope, ite_eq_left rfl, neg_mul, neg_nonpos]
    exact mul_nonneg hβ (fermiWeight_pos _).le
  · exact key a b hab

/-! ### The density matrix in the eigenbasis -/

/-- The unitary matrix of the eigenvectors of `h`: `U x i = φ_i(x)`. -/
noncomputable abbrev eigenbasis (hh : h.IsHermitian) : Matrix m m ℂ := hh.eigenvectorUnitary

private theorem conjTranspose_mul_eigenbasis (hh : h.IsHermitian) :
    (eigenbasis hh)ᴴ * eigenbasis hh = 1 :=
  Unitary.coe_star_mul_self _

private theorem eigenbasis_mul_conjTranspose (hh : h.IsHermitian) :
    eigenbasis hh * (eigenbasis hh)ᴴ = 1 :=
  Unitary.coe_mul_star_self _

private theorem conj_mul_conj (hh : h.IsHermitian) (a b : Matrix m m ℂ) :
    eigenbasis hh * a * (eigenbasis hh)ᴴ * (eigenbasis hh * b * (eigenbasis hh)ᴴ)
      = eigenbasis hh * (a * b) * (eigenbasis hh)ᴴ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (eigenbasis hh)ᴴ (eigenbasis hh), conjTranspose_mul_eigenbasis,
    Matrix.one_mul]

private theorem conj_one (hh : h.IsHermitian) :
    eigenbasis hh * 1 * (eigenbasis hh)ᴴ = 1 := by
  rw [Matrix.mul_one, eigenbasis_mul_conjTranspose]

/-- The exponential of `s β (h - μ)` in the eigenbasis. -/
private theorem exp_smul_eq (hh : h.IsHermitian) (β μ s : ℝ) :
    exp (s • β • (h - μ • 1))
      = eigenbasis hh
        * diagonal (fun i => (Real.exp (s * (β * (hh.eigenvalues i - μ))) : ℂ))
        * (eigenbasis hh)ᴴ := by
  set U : (Matrix m m ℂ)ˣ := ⟨eigenbasis hh, (eigenbasis hh)ᴴ, eigenbasis_mul_conjTranspose hh,
    conjTranspose_mul_eigenbasis hh⟩ with hU
  have hspec : h = eigenbasis hh * diagonal (fun i => (hh.eigenvalues i : ℂ))
      * (eigenbasis hh)ᴴ := hh.spectral_theorem
  have hX : s • β • (h - μ • 1)
      = U.val * diagonal (fun i => ((s * (β * (hh.eigenvalues i - μ)) : ℝ) : ℂ)) * (U⁻¹).val := by
    have hd : diagonal (fun i => ((s * (β * (hh.eigenvalues i - μ)) : ℝ) : ℂ))
        = s • β • (diagonal (fun i => (hh.eigenvalues i : ℂ)) - μ • 1) := by
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · simp [Complex.real_smul]
      · simp [hij]
    change _ = eigenbasis hh * _ * (eigenbasis hh)ᴴ
    rw [hd]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
    rw [← hspec, conj_one hh]
  rw [hX, Matrix.exp_units_conj, Matrix.exp_diagonal]
  change eigenbasis hh * diagonal _ * (eigenbasis hh)ᴴ = _
  congr 3
  funext i
  rw [Pi.exp_def, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

private theorem one_add_exp_mul (hh : h.IsHermitian) (β μ : ℝ) :
    (1 + exp (β • (h - μ • 1)))
      * (eigenbasis hh * diagonal (fun i => (fermi (β * (hh.eigenvalues i - μ)) : ℂ))
        * (eigenbasis hh)ᴴ) = 1 := by
  have he := exp_smul_eq hh β μ 1
  simp only [one_smul, one_mul] at he
  rw [he]
  conv_lhs => arg 1; arg 1; rw [← conj_one hh]
  rw [← Matrix.add_mul, ← Matrix.mul_add, conj_mul_conj, ← diagonal_one, diagonal_add,
    diagonal_mul_diagonal]
  have h1 : ∀ i, (1 + (Real.exp (β * (hh.eigenvalues i - μ)) : ℂ))
      * fermi (β * (hh.eigenvalues i - μ)) = 1 := fun i => by
    have h : (1 + Real.exp (β * (hh.eigenvalues i - μ))) * fermi (β * (hh.eigenvalues i - μ))
        = 1 := by
      rw [fermi, add_comm, mul_inv_cancel₀ (add_pos (Real.exp_pos _) one_pos).ne']
    exact_mod_cast h
  simp only [h1, diagonal_one, conj_one hh]

/-- **The density matrix has Fermi's occupations in the eigenbasis of `h`.** -/
theorem densityMatrix_eq (hh : h.IsHermitian) (β μ : ℝ) :
    densityMatrix β μ h = eigenbasis hh
      * diagonal (fun i => (fermi (β * (hh.eigenvalues i - μ)) : ℂ)) * (eigenbasis hh)ᴴ :=
  inv_eq_right_inv (one_add_exp_mul hh β μ)

/-- **`ρ_xy` is the mean value of `c†_y c_x`** in the state of independent fermions with the
occupation matrix `ρ`, the grand canonical state (`fermionState_fermi`, `fermionState_conj`). -/
theorem trace_fermionState_densityMatrix [LinearOrder m] (hh : h.IsHermitian) (β μ : ℝ)
    (x y : m) :
    (fermionState (densityMatrix β μ h) * exteriorDeriv (Matrix.single y x 1)).trace
      = densityMatrix β μ h x y := by
  have hρ : (densityMatrix β μ h).IsHermitian := by
    rw [densityMatrix_eq hh]
    refine isHermitian_mul_mul_conjTranspose _ (isHermitian_diagonal_of_self_adjoint _ ?_)
    funext i
    exact Complex.conj_ofReal _
  rw [trace_fermionState_mul_exteriorDeriv hρ, trace_mul_single, MulOpposite.op_one, one_smul]

/-! ### First order in a perturbation -/

/-- `∫_0^1 e^{s a + (1 - s) b} ds`. -/
private theorem integral_exp_mul_exp (a b : ℝ) :
    ∫ s in (0 : ℝ)..1, Real.exp (s * a) * Real.exp ((1 - s) * b)
      = if a = b then Real.exp a else (Real.exp a - Real.exp b) / (a - b) := by
  have h : ∀ s, Real.exp (s * a) * Real.exp ((1 - s) * b)
      = Real.exp b * Real.exp ((a - b) * s) := fun s => by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  simp only [h, intervalIntegral.integral_const_mul]
  split_ifs with hab
  · simp [hab]
  · have hc : a - b ≠ 0 := sub_ne_zero.2 hab
    rw [intervalIntegral.integral_comp_mul_left (fun t => Real.exp t) hc, integral_exp,
      mul_zero, mul_one, Real.exp_zero, smul_eq_mul, Real.exp_sub]
    field_simp

/-- The identity `-f_a f_b β ∫_0^1 e^{sx_a + (1-s)x_b} ds = (f_a - f_b)/(a - b)`. -/
private theorem fermi_mul_integral (β μ a b : ℝ) :
    -(fermi (β * (a - μ)) * fermi (β * (b - μ))) * β
        * (∫ s in (0 : ℝ)..1, Real.exp (s * (β * (a - μ)))
          * Real.exp ((1 - s) * (β * (b - μ))))
      = fermiSlope β μ a b := by
  rcases eq_or_ne β 0 with rfl | hβ
  · simp [fermiSlope]
  have hf : ∀ x, fermi x = (Real.exp x + 1)⁻¹ := fun x => rfl
  have h1 : ∀ x, Real.exp x + 1 ≠ 0 := fun x => (add_pos (Real.exp_pos x) one_pos).ne'
  rw [integral_exp_mul_exp, fermiSlope]
  rcases eq_or_ne a b with rfl | hab
  · rw [ite_eq_left rfl, ite_eq_left rfl, fermiWeight, hf]
    have := h1 (β * (a - μ))
    field_simp
  · have hx : β * (a - μ) ≠ β * (b - μ) := fun h =>
      hab (sub_left_inj.1 (mul_left_cancel₀ hβ h))
    have e : β * (a - μ) - β * (b - μ) = β * (a - b) := by ring
    rw [ite_eq_right hab, ite_eq_right hx, e, hf, hf]
    have := h1 (β * (a - μ))
    have := h1 (β * (b - μ))
    have := sub_ne_zero.2 hab
    field_simp
    ring

/-- The matrix element `⟨φ_i, M φ_j⟩` as a linear function of `M`. -/
private noncomputable def element (U : Matrix m m ℂ) (i j : m) : Matrix m m ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => (Uᴴ * M * U) i j
      map_add' := fun M M' => by rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
      map_smul' := fun c M => by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, RingHom.id_apply] }

omit [DecidableEq m] in
private theorem element_apply (U M : Matrix m m ℂ) (i j : m) :
    element U i j M = (Uᴴ * M * U) i j := rfl

private theorem conj_cancel (hh : h.IsHermitian) (a b M : Matrix m m ℂ) :
    (eigenbasis hh)ᴴ * (eigenbasis hh * a * (eigenbasis hh)ᴴ * M
        * (eigenbasis hh * b * (eigenbasis hh)ᴴ)) * eigenbasis hh
      = a * ((eigenbasis hh)ᴴ * M * eigenbasis hh) * b := by
  simp only [Matrix.mul_assoc]
  rw [conjTranspose_mul_eigenbasis, Matrix.mul_one, ← Matrix.mul_assoc (eigenbasis hh)ᴴ
    (eigenbasis hh), conjTranspose_mul_eigenbasis, Matrix.one_mul]

/-- **First-order perturbation theory of the density matrix**: in the eigenbasis of `h` the
derivative of `ρ(h + λV)` at `λ = 0` has the elements `V_ij (f_i - f_j)/(ε_i - ε_j)`. -/
theorem hasDerivAt_densityMatrix (hh : h.IsHermitian) (β μ : ℝ) (V : Matrix m m ℂ)
    (i j : m) :
    HasDerivAt
      (fun l : ℝ => ((eigenbasis hh)ᴴ * densityMatrix β μ (h + l • V) * eigenbasis hh) i j)
      (((eigenbasis hh)ᴴ * V * eigenbasis hh) i j
        * fermiSlope β μ (hh.eigenvalues i) (hh.eigenvalues j)) 0 := by
  set U := eigenbasis hh with hU
  set X := β • (h - μ • (1 : Matrix m m ℂ)) with hX
  set Y := β • V with hY
  set R := U * diagonal (fun k => (fermi (β * (hh.eigenvalues k - μ)) : ℂ)) * Uᴴ with hR
  have h1 : (1 + exp X) * R = 1 := one_add_exp_mul hh β μ
  have h2 : R * (1 + exp X) = 1 := mul_eq_one_comm.1 h1
  set u : (Matrix m m ℂ)ˣ := ⟨1 + exp X, R, h1, h2⟩ with hu
  have harg : ∀ l : ℝ, β • (h + l • V - μ • 1) = X + l • Y := fun l => by
    rw [hX, hY, smul_sub, smul_add, smul_sub, smul_comm β l V]
    abel
  have hfun : (fun l : ℝ => (Uᴴ * densityMatrix β μ (h + l • V) * U) i j)
      = fun l => element U i j (Ring.inverse (1 + exp (X + l • Y))) := by
    funext l
    rw [element_apply, densityMatrix, harg, nonsing_inv_eq_ringInverse]
  rw [hfun]
  have hD := (hasDerivAt_exp_add_smul X Y).const_add 1
  have hinv : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix m m ℂ) ↑u⁻¹ ↑u⁻¹)
      (1 + exp (X + (0 : ℝ) • Y)) := by
    have e : (1 + exp (X + (0 : ℝ) • Y)) = (u : Matrix m m ℂ) := by
      rw [zero_smul, add_zero]
    rw [e]
    exact hasFDerivAt_ringInverse u
  have h := (element U i j).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hinv.comp_hasDerivAt 0 hD)
  refine h.congr_deriv ?_
  set D := ∫ s in (0 : ℝ)..1, exp (s • X) * Y * exp ((1 - s) • X) with hDdef
  -- the matrix element of the derivative of the exponential
  have hint : IntervalIntegrable (fun s : ℝ => exp (s • X) * Y * exp ((1 - s) • X))
      MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    let +nondep : NormedAlgebra ℚ (Matrix m m ℂ) := .restrictScalars ℚ ℝ (Matrix m m ℂ)
    have := NormedSpace.exp_continuous (𝔸 := Matrix m m ℂ)
    fun_prop
  have hel : element U i j D = (Uᴴ * Y * U) i j
      * ((∫ s in (0 : ℝ)..1, Real.exp (s * (β * (hh.eigenvalues i - μ)))
        * Real.exp ((1 - s) * (β * (hh.eigenvalues j - μ))) : ℝ) : ℂ) := by
    rw [hDdef, ← (element U i j).intervalIntegral_comp_comm hint,
      ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [element_apply, hX, exp_smul_eq hh β μ s, exp_smul_eq hh β μ (1 - s), hU, conj_cancel,
      mul_diagonal, diagonal_mul]
    push_cast
    ring
  have hRel : element U i j (R * D * R) = (fermi (β * (hh.eigenvalues i - μ)) : ℂ)
      * element U i j D * fermi (β * (hh.eigenvalues j - μ)) := by
    rw [element_apply, element_apply, hR, hU, conj_cancel, mul_diagonal, diagonal_mul]
  have hYel : (Uᴴ * Y * U) i j = β * (Uᴴ * V * U) i j := by
    rw [hY, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Complex.real_smul]
  have happ : (-ContinuousLinearMap.mulLeftRight ℝ (Matrix m m ℂ) ↑u⁻¹ ↑u⁻¹) D = -(R * D * R) :=
    rfl
  rw [happ, map_neg, hRel, hel, hYel, ← fermi_mul_integral β μ]
  push_cast
  ring

/-! ### The static susceptibility -/

/-- The products `φ_i(x) φ̄_j(x)`. -/
noncomputable def pairAmplitude (hh : h.IsHermitian) : Matrix (m × m) m ℂ :=
  Matrix.of fun p x => eigenbasis hh x p.1 * conj (eigenbasis hh x p.2)

/-- **The static susceptibility** `χ_xy = ∑_ij (f_i - f_j)/(ε_j - ε_i) φ̄_i(x) φ_j(x) φ_i(y)
φ̄_j(y)`. -/
noncomputable def susceptibility (β μ : ℝ) (hh : h.IsHermitian) : Matrix m m ℂ :=
  (pairAmplitude hh)ᴴ
    * diagonal (fun p : m × m =>
      ((-fermiSlope β μ (hh.eigenvalues p.1) (hh.eigenvalues p.2) : ℝ) : ℂ))
    * pairAmplitude hh

theorem susceptibility_apply (hh : h.IsHermitian) (β μ : ℝ) (x y : m) :
    susceptibility β μ hh x y = ∑ i, ∑ j,
      ((-fermiSlope β μ (hh.eigenvalues i) (hh.eigenvalues j) : ℝ) : ℂ)
        * (conj (eigenbasis hh x i) * eigenbasis hh x j
          * (eigenbasis hh y i * conj (eigenbasis hh y j))) := by
  rw [susceptibility, Matrix.mul_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, conjTranspose_apply]
  simp only [pairAmplitude, of_apply, star_mul', Complex.star_def, Complex.conj_conj]
  ring

theorem posSemidef_susceptibility (hh : h.IsHermitian) (hβ : 0 ≤ β) (μ : ℝ) :
    (susceptibility β μ hh).PosSemidef := by
  refine (PosSemidef.diagonal fun p => ?_).conjTranspose_mul_mul_same _
  exact Complex.zero_le_real.2 (neg_nonneg.2 (fermiSlope_nonpos hβ _ _ _))

/-- The susceptibility is symmetric (and, being Hermitian, real). -/
theorem susceptibility_comm (hh : h.IsHermitian) (β μ : ℝ) (x y : m) :
    susceptibility β μ hh x y = susceptibility β μ hh y x := by
  rw [susceptibility_apply, susceptibility_apply, sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [fermiSlope_comm]
  ring

/-- **A potential at the site `x` changes the density at `y` by `-χ_xy`** per unit of its
strength. -/
theorem hasDerivAt_density (hh : h.IsHermitian) (β μ : ℝ) (x y : m) :
    HasDerivAt (fun l : ℝ => densityMatrix β μ (h + l • Matrix.single x x 1) y y)
      (-susceptibility β μ hh x y) 0 := by
  set U := eigenbasis hh with hU
  -- back from the eigenbasis to the sites
  have hback : ∀ M : Matrix m m ℂ, M y y = ∑ i, ∑ j, U y i * (Uᴴ * M * U) i j * conj (U y j) := by
    intro M
    have e : M = U * (Uᴴ * M * U) * Uᴴ := by
      simp only [Matrix.mul_assoc]
      rw [eigenbasis_mul_conjTranspose, Matrix.mul_one, ← Matrix.mul_assoc,
        eigenbasis_mul_conjTranspose, Matrix.one_mul]
    conv_lhs => rw [e]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply (M := U), conjTranspose_apply, Complex.star_def, sum_mul]
    exact sum_comm
  have hsum := HasDerivAt.fun_sum (u := univ) fun i _ => HasDerivAt.fun_sum (u := univ) fun j _ =>
    ((hasDerivAt_densityMatrix hh β μ (Matrix.single x x 1) i j).const_mul (U y i)).mul_const
      (conj (U y j))
  have e : (fun l : ℝ => densityMatrix β μ (h + l • Matrix.single x x 1) y y)
      = fun l => ∑ i, ∑ j, U y i
        * (Uᴴ * densityMatrix β μ (h + l • Matrix.single x x 1) * U : Matrix m m ℂ) i j
        * conj (U y j) :=
    funext fun l => hback _
  rw [e]
  refine hsum.congr_deriv ?_
  have hV : ∀ i j, (Uᴴ * Matrix.single x x 1 * U : Matrix m m ℂ) i j = conj (U x i) * U x j := by
    intro i j
    rw [Matrix.mul_apply, sum_eq_single x]
    · rw [mul_single_apply_same, conjTranspose_apply, mul_one, Complex.star_def]
    · intro k _ hk
      rw [mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
    · simp
  rw [susceptibility_apply, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← hU, hV, Complex.ofReal_neg]
  ring

end PhysicsMath.CondensedMatter.ElectronResponse
