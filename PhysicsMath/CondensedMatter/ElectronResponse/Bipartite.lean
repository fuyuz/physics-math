module

public import PhysicsMath.CondensedMatter.ElectronResponse.DensityMatrix

/-!
# The coupling of localized spins on a bipartite lattice

A lattice is bipartite if it has two sublattices, `s_x = ±1`, and `h` connects only different
ones: `s_x h_xy s_y = -h_xy`. At half filling, `μ = 0`, the susceptibility of `DensityMatrix.lean`
then has the sign of the sublattices at every temperature:

`s_x s_y χ_xy ≥ 0`.

Two localized spins `S_x`, `S_y` that act on the electrons at the sites `x` and `y` through
`J S · σ` have in second order an energy proportional to `-J² χ_xy S_x · S_y` (Ruderman, Kittel,
Kasuya, Yosida): **ferromagnetic on the same sublattice, antiferromagnetic on different ones**.

The proof writes `(f_i - f_j)/(ε_j - ε_i) = ∫_0^β e^{τ(ε_i - ε_j)} f_i (1 - f_j) dτ`. The
symmetry `φ → s φ`, `ε → -ε` turns the sum over `j` into `s_x s_y` times the sum over `i`, so that
the integrand is `s_x s_y` times a square.

## Physical assumptions
Those of `ElectronResponse/DensityMatrix.lean`. The formula for the energy of the two localized
spins is second-order perturbation theory; it is not derived here.

## Main results
- `densityMatrix_apply_self_of_bipartite`: at `μ = 0` every site holds half an electron per spin
- `susceptibility_bipartite_nonneg`: **`s_x s_y χ_xy ≥ 0`**

## Not covered
The distance dependence of the coupling in a metal, other fillings, the energy of the localized
spins.

## References
- M. A. Ruderman, C. Kittel, *Indirect Exchange Coupling of Nuclear Magnetic Moments by Conduction
  Electrons*, Phys. Rev. **96**, 99 (1954)
- T. Kasuya, *A theory of metallic ferro- and antiferromagnetism on Zener's model*, Prog. Theor.
  Phys. **16**, 45 (1956)
- K. Yosida, *Magnetic properties of Cu-Mn alloys*, Phys. Rev. **106**, 893 (1957)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.ElectronResponse

open Matrix Finset
open PhysicsMath.Mathematics
open scoped ComplexOrder ComplexConjugate

variable {m : Type*} [Fintype m] [DecidableEq m] {h : Matrix m m ℂ} {β : ℝ}

/-- Two diagonalizations of the same matrix give the same function of it. -/
private theorem conj_diagonal_congr {U W : Matrix m m ℂ} (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1)
    (hW : W * Wᴴ = 1) (hW' : Wᴴ * W = 1) (d e : m → ℝ)
    (heq : U * diagonal (fun i => (d i : ℂ)) * Uᴴ = W * diagonal (fun i => (e i : ℂ)) * Wᴴ)
    (F : ℝ → ℂ) :
    U * diagonal (fun i => F (d i)) * Uᴴ = W * diagonal (fun i => F (e i)) * Wᴴ := by
  set V := Uᴴ * W with hV
  have h1 : diagonal (fun i => (d i : ℂ)) * V = V * diagonal (fun i => (e i : ℂ)) := by
    have h := congrArg (fun M => Uᴴ * M * W) heq
    simp only [Matrix.mul_assoc] at h
    rw [hW', Matrix.mul_one, ← Matrix.mul_assoc Uᴴ U, hU', Matrix.one_mul] at h
    rw [hV, h, Matrix.mul_assoc]
  have h2 : diagonal (fun i => F (d i)) * V = V * diagonal (fun i => F (e i)) := by
    ext i j
    have h := congrFun (congrFun h1 i) j
    rw [diagonal_mul, mul_diagonal] at h ⊢
    rcases eq_or_ne (V i j) 0 with h0 | h0
    · rw [h0, mul_zero, zero_mul]
    · rw [mul_comm (V i j)] at h
      rw [Complex.ofReal_injective (mul_right_cancel₀ h0 h), mul_comm]
  have hUV : U * V = W := by rw [hV, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hVW : V * Wᴴ = Uᴴ := by rw [hV, Matrix.mul_assoc, hW, Matrix.mul_one]
  have h3 := congrArg (fun M => U * M * Wᴴ) h2
  simp only [Matrix.mul_assoc] at h3
  rw [hVW, ← Matrix.mul_assoc U V, hUV] at h3
  simpa only [Matrix.mul_assoc] using h3

/-- The function `F(h)` in the eigenbasis of `h`. -/
private noncomputable def ofEigen (hh : h.IsHermitian) (F : ℝ → ℂ) : Matrix m m ℂ :=
  eigenbasis hh * diagonal (fun i => F (hh.eigenvalues i)) * (eigenbasis hh)ᴴ

private theorem ofEigen_apply (hh : h.IsHermitian) (F : ℝ → ℂ) (x y : m) :
    ofEigen hh F x y
      = ∑ i, eigenbasis hh x i * F (hh.eigenvalues i) * conj (eigenbasis hh y i) := by
  rw [ofEigen, Matrix.mul_apply]
  exact sum_congr rfl fun i _ => by rw [mul_diagonal, conjTranspose_apply, Complex.star_def]

/-- **The sublattice symmetry**: `F(-h) = S F(h) S` with `S = diag(s)`. -/
private theorem ofEigen_neg (hh : h.IsHermitian) {s : m → ℝ} (hs : ∀ x, s x * s x = 1)
    (hb : ∀ x y, (s x : ℂ) * h x y * s y = -h x y) (F : ℝ → ℂ) (x y : m) :
    ofEigen hh (fun a => F (-a)) x y = s x * s y * ofEigen hh F x y := by
  set U := eigenbasis hh with hU
  set S : Matrix m m ℂ := diagonal fun x => (s x : ℂ) with hS
  have hSS : S * S = 1 := by
    rw [hS, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun x => by exact_mod_cast hs x)
  have hSH : Sᴴ = S := by
    rw [hS, diagonal_conjTranspose]
    exact congrArg diagonal (funext fun x => Complex.conj_ofReal _)
  have hShS : S * h * S = -h := by
    ext a c
    rw [hS, mul_diagonal, diagonal_mul, Matrix.neg_apply]
    exact hb a c
  have h1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have h2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have h3 : S * U * (S * U)ᴴ = 1 := by
    rw [conjTranspose_mul, hSH, Matrix.mul_assoc, ← Matrix.mul_assoc U, h1, Matrix.one_mul, hSS]
  have h4 : (S * U)ᴴ * (S * U) = 1 := by
    rw [conjTranspose_mul, hSH, Matrix.mul_assoc, ← Matrix.mul_assoc S, hSS, Matrix.one_mul, h2]
  have hspec : h = U * diagonal (fun i => (hh.eigenvalues i : ℂ)) * Uᴴ := hh.spectral_theorem
  -- `-h` has the eigenvectors `s φ_i`
  have heq : U * diagonal (fun i => (hh.eigenvalues i : ℂ)) * Uᴴ
      = S * U * diagonal (fun i => ((-hh.eigenvalues i : ℝ) : ℂ)) * (S * U)ᴴ := by
    have hneg : diagonal (fun i => ((-hh.eigenvalues i : ℝ) : ℂ))
        = -diagonal fun i => (hh.eigenvalues i : ℂ) := by
      rw [diagonal_neg]
      exact congrArg diagonal (funext fun i => Complex.ofReal_neg _)
    have e : S * U * diagonal (fun i => (hh.eigenvalues i : ℂ)) * (S * U)ᴴ = S * h * S := by
      conv_rhs => rw [hspec]
      rw [conjTranspose_mul, hSH]
      simp only [Matrix.mul_assoc]
    rw [hneg, Matrix.mul_neg, Matrix.neg_mul, e, hShS, neg_neg, ← hspec]
  have h5 := conj_diagonal_congr h1 h2 h3 h4 _ _ heq fun a => F (-a)
  simp only [neg_neg] at h5
  have h6 : ofEigen hh (fun a => F (-a)) = S * ofEigen hh F * S := by
    rw [ofEigen, ← hU, h5, ofEigen, ← hU, conjTranspose_mul, hSH]
    simp only [Matrix.mul_assoc]
  rw [h6, hS, mul_diagonal, diagonal_mul]
  ring

private theorem one_sub_fermi (a : ℝ) : 1 - fermi a = fermi (-a) := (fermi_neg a).symm

/-- **At `μ = 0` every site of a bipartite lattice is half filled.** -/
theorem densityMatrix_apply_self_of_bipartite (hh : h.IsHermitian) {s : m → ℝ}
    (hs : ∀ x, s x * s x = 1) (hb : ∀ x y, (s x : ℂ) * h x y * s y = -h x y) (β : ℝ) (x : m) :
    densityMatrix β 0 h x x = 1 / 2 := by
  have hρ : densityMatrix β 0 h = ofEigen hh fun a => (fermi (β * a) : ℂ) := by
    rw [densityMatrix_eq hh, ofEigen]
    simp only [sub_zero]
  have h1 : ofEigen hh (fun a => (fermi (β * -a) : ℂ)) x x
      = 1 - ofEigen hh (fun a => (fermi (β * a) : ℂ)) x x := by
    have e : (fun a => (fermi (β * -a) : ℂ)) = fun a => 1 - (fermi (β * a) : ℂ) :=
      funext fun a => by
        rw [mul_neg, ← one_sub_fermi, Complex.ofReal_sub, Complex.ofReal_one]
    have h1 : eigenbasis hh * (eigenbasis hh)ᴴ = 1 := Unitary.coe_mul_star_self _
    have h2 : ofEigen hh (fun a => 1 - (fermi (β * a) : ℂ))
        = 1 - ofEigen hh fun a => (fermi (β * a) : ℂ) := by
      rw [ofEigen, ofEigen, ← diagonal_sub, diagonal_one, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, h1]
    rw [e, h2, Matrix.sub_apply, one_apply_eq]
  rw [ofEigen_neg hh hs hb (fun a => (fermi (β * a) : ℂ)), ← Complex.ofReal_mul, hs,
    Complex.ofReal_one, one_mul] at h1
  rw [hρ]
  linear_combination (1 / 2 : ℂ) * h1

/-- `(f(a) - f(b))/(b - a) = ∫_0^β e^{τ(a-b)} f(a) (1 - f(b)) dτ` for Fermi's function. -/
private theorem neg_fermiSlope_eq_integral (β a b : ℝ) :
    -fermiSlope β 0 a b
      = ∫ τ in (0 : ℝ)..β, Real.exp (τ * a) * fermi (β * a)
        * (Real.exp (-(τ * b)) * fermi (-(β * b))) := by
  have h : ∀ τ : ℝ, Real.exp (τ * a) * fermi (β * a) * (Real.exp (-(τ * b)) * fermi (-(β * b)))
      = fermi (β * a) * fermi (-(β * b)) * Real.exp ((a - b) * τ) := fun τ => by
    have e : Real.exp ((a - b) * τ) = Real.exp (τ * a) * Real.exp (-(τ * b)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [e]
    ring
  simp only [h, intervalIntegral.integral_const_mul, fermiSlope, sub_zero]
  rcases eq_or_ne a b with rfl | hab
  · have hw : fermiWeight (β * a) = fermi (β * a) * fermi (-(β * a)) := by
      rw [fermiWeight, fermi, fermi, Real.exp_neg]
      have := (add_pos (Real.exp_pos (β * a)) one_pos).ne'
      field_simp
      ring
    rw [ite_eq_left rfl, hw]
    simp only [sub_self, zero_mul, Real.exp_zero, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one]
    ring
  · have hc : a - b ≠ 0 := sub_ne_zero.2 hab
    have key : fermi (β * a) * fermi (-(β * b)) * (Real.exp ((a - b) * β) - 1)
        = fermi (β * b) - fermi (β * a) := by
      have e : Real.exp ((a - b) * β) = Real.exp (β * a) / Real.exp (β * b) := by
        rw [← Real.exp_sub]
        ring_nf
      have h1 := (add_pos (Real.exp_pos (β * a)) one_pos).ne'
      have h2 := (add_pos (Real.exp_pos (β * b)) one_pos).ne'
      have h3 := (Real.exp_pos (β * b)).ne'
      rw [e, fermi, fermi, fermi, Real.exp_neg]
      field_simp
      ring
    rw [ite_eq_right hab, intervalIntegral.integral_comp_mul_left (fun t => Real.exp t) hc,
      integral_exp, mul_zero, Real.exp_zero, smul_eq_mul]
    field_simp
    rw [mul_comm β (a - b)]
    linear_combination -key

/-- **The sign of the coupling on a bipartite lattice**: at half filling `s_x s_y χ_xy ≥ 0`, at
every temperature. -/
theorem susceptibility_bipartite_nonneg (hh : h.IsHermitian) {s : m → ℝ}
    (hs : ∀ x, s x * s x = 1) (hb : ∀ x y, (s x : ℂ) * h x y * s y = -h x y) (hβ : 0 ≤ β)
    (x y : m) : 0 ≤ (s x : ℂ) * s y * susceptibility β 0 hh x y := by
  set F : ℝ → ℝ → ℂ := fun τ a => (Real.exp (τ * a) * fermi (β * a) : ℝ) with hF
  set A : ℝ → Matrix m m ℂ := fun τ => ofEigen hh (F τ) with hA
  have hcont : ∀ x y : m, Continuous fun τ => A τ x y := by
    intro x y
    simp only [hA, ofEigen_apply, hF]
    fun_prop
  -- `χ_xy = ∫ A_yx (S A S)_xy`
  have hint : susceptibility β 0 hh x y
      = ∫ τ in (0 : ℝ)..β, A τ y x * ofEigen hh (fun a => F τ (-a)) x y := by
    have e : ∀ τ, A τ y x * ofEigen hh (fun a => F τ (-a)) x y = ∑ i, ∑ j,
        ((Real.exp (τ * hh.eigenvalues i) * fermi (β * hh.eigenvalues i)
          * (Real.exp (-(τ * hh.eigenvalues j)) * fermi (-(β * hh.eigenvalues j))) : ℝ) : ℂ)
        * (conj (eigenbasis hh x i) * eigenbasis hh x j
          * (eigenbasis hh y i * conj (eigenbasis hh y j))) := by
      intro τ
      rw [hA]
      dsimp only
      rw [ofEigen_apply, ofEigen_apply, sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp only [hF, mul_neg, Complex.ofReal_mul]
      ring
    have hi : ∀ i j : m, IntervalIntegrable (fun τ : ℝ =>
        ((Real.exp (τ * hh.eigenvalues i) * fermi (β * hh.eigenvalues i)
          * (Real.exp (-(τ * hh.eigenvalues j)) * fermi (-(β * hh.eigenvalues j))) : ℝ) : ℂ)
        * (conj (eigenbasis hh x i) * eigenbasis hh x j
          * (eigenbasis hh y i * conj (eigenbasis hh y j)))) MeasureTheory.volume 0 β :=
      fun i j => (by fun_prop : Continuous _).intervalIntegrable _ _
    simp only [e]
    rw [susceptibility_apply, intervalIntegral.integral_finsetSum fun i _ => ?_]
    swap
    · exact (by fun_prop : Continuous _).intervalIntegrable _ _
    refine sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => hi i j]
    refine sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      ← neg_fermiSlope_eq_integral]
  -- which is `s_x s_y ∫ |A_xy|²`
  have hsq : ∀ τ, A τ y x * ofEigen hh (fun a => F τ (-a)) x y
      = s x * s y * (Complex.normSq (A τ x y) : ℂ) := by
    intro τ
    have hherm : (A τ).IsHermitian := by
      refine isHermitian_mul_mul_conjTranspose _ (isHermitian_diagonal_of_self_adjoint _ ?_)
      funext i
      exact Complex.conj_ofReal _
    rw [ofEigen_neg hh hs hb (F τ), ← hherm.apply y x, Complex.star_def,
      Complex.normSq_eq_conj_mul_self]
    ring
  rw [hint]
  simp only [hsq, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  rw [← mul_assoc]
  have h1 : (s x : ℂ) * s y * (s x * s y) = 1 := by
    have e : s x * s y * (s x * s y) = 1 := by
      linear_combination (s y * s y) * hs x + hs y
    exact_mod_cast e
  rw [h1, one_mul]
  exact Complex.zero_le_real.2 (intervalIntegral.integral_nonneg hβ fun _ _ =>
    Complex.normSq_nonneg _)

end PhysicsMath.CondensedMatter.ElectronResponse
