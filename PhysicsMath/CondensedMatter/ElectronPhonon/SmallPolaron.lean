module

public import PhysicsMath.CondensedMatter.ElectronPhonon.NumberStates
public import PhysicsMath.Mathematics.VectorQuadraticBound

/-!
# Bounds for small polarons (Holstein; Lang and Firsov)

One electron hops between the sites `x` of a finite set `Λ` and is coupled at each site to the
vibrations. Its wave function is a function `ψ : Λ → D` with values in the states of the vibrations,
and

`(Hψ)(x) = -∑_y T_{xy} ψ(y) + (∑ ω_j a†_j a_j + ∑_j g_{xj} (a_j + a†_j)) ψ(x)`,

with `T` real and symmetric and `g` real. This model is not solvable. With `Δ_x = ∑ g_{xj}²/ω_j` and
`⟨u, Tu⟩ ≤ λ ‖u‖²`:

* lower bound: `E ≥ -(max_x Δ_x + λ)`;
* upper bound of Lang and Firsov, from `∑_x u_x δ_x ⊗ |-g_x/ω⟩`:
  `-∑ Δ_x u_x² - ∑_{x,y} u_x T_{xy} u_y e^{-‖h_x - h_y‖²/2}`, `h_x = g_x/ω`: **the hopping is
  reduced by the overlap of the clouds of quanta**;
* upper bound from a product state: `-⟨u, Tu⟩ - ∑_j (∑_x u_x² g_{xj})²/ω_j`.

For one mode of frequency `ω` at every site with the coupling `g` the clouds reduce the hopping by
`e^{-g²/ω²}`.

## Physical input
Harmonic vibrations with finitely many modes, a coupling linear in the displacements and diagonal in
the sites, and a hopping matrix. They are inputs that describe the system; the model of Holstein
and tight binding are approximations. No new postulate.

## Main definitions
- `smallPolaronHamiltonian M ω T g`, `smallPolaronEnergy`
- `siteRelaxation ω g x`: `Δ_x`

## Main results
- `inner_smallPolaronHamiltonian`: the energy of a state
- `le_smallPolaronEnergy`: **the lower bound**
- `smallPolaronEnergy_langFirsov`: **the energy of the state of Lang and Firsov**
- `smallPolaronEnergy_product`: the energy of the product state
- `neg_le_smallPolaronEnergy_product`: for all states of the vibrations, a product has at least
  the energy of the best coherent state
- `langFirsov_oneModePerSite`, `product_oneModePerSite`: the model with one mode per site

## Not covered
The ground state energy of the model, the limit of many sites, finite temperature.

## References
- T. Holstein, *Studies of polaron motion: Part I. The molecular-crystal model*,
  Ann. Phys. 8, 325 (1959); *Part II. The "small" polaron*, Ann. Phys. 8, 343 (1959)
- I. G. Lang, Yu. A. Firsov, *Kinetic theory of semiconductors with low mobility*,
  Sov. Phys. JETP 16, 1301 (1963)
-/

@[expose] public section

open PhysicsMath.Mathematics
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.CondensedMatter.ElectronPhonon

variable {Λ κ D : Type*} [Fintype Λ] [Fintype κ] [DecidableEq κ] [NormedAddCommGroup D]
  [InnerProductSpace ℂ D]

/-- The relaxation energy `Δ_x = ∑_j g_{xj}²/ω_j` of the electron at the site `x`. -/
noncomputable def siteRelaxation (ω : κ → ℝ) (g : Λ → κ → ℝ) (x : Λ) : ℝ :=
  ∑ j, g x j ^ 2 / ω j

omit [Fintype Λ] [DecidableEq κ] in
private theorem relaxationEnergy_ofReal (ω : κ → ℝ) (g : Λ → κ → ℝ) (x : Λ) :
    relaxationEnergy ω (fun j => (g x j : ℂ)) = siteRelaxation ω g x := by
  simp only [relaxationEnergy, siteRelaxation, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **The Hamiltonian** of one electron on the sites `Λ` coupled to the vibrations. -/
noncomputable def smallPolaronHamiltonian (M : BosonModes κ D) (ω : κ → ℝ) (T : Λ → Λ → ℝ)
    (G : Λ → κ → ℝ) (ψ : Λ → D) (x : Λ) : D :=
  -∑ y, (T x y : ℂ) • ψ y + M.linearHamiltonian ω (fun j => (G x j : ℂ)) (ψ x)

/-- The energy `-∑ T_{xy} Re⟨ψ_x, ψ_y⟩ + ∑_x ⟨ψ_x, H_x ψ_x⟩` of a state. -/
noncomputable def smallPolaronEnergy (M : BosonModes κ D) (ω : κ → ℝ) (T : Λ → Λ → ℝ)
    (G : Λ → κ → ℝ) (ψ : Λ → D) : ℝ :=
  -∑ x, ∑ y, T x y * (⟪ψ x, ψ y⟫_ℂ).re
    + ∑ x, (⟪ψ x, M.linearHamiltonian ω (fun j => (G x j : ℂ)) (ψ x)⟫_ℂ).re

variable {M : BosonModes κ D} {ω : κ → ℝ} {T : Λ → Λ → ℝ} {G : Λ → κ → ℝ}

/-- For a symmetric hopping matrix, `⟨ψ, Hψ⟩` is the energy. -/
theorem inner_smallPolaronHamiltonian (hT : ∀ x y, T x y = T y x) (ψ : Λ → D) :
    ∑ x, ⟪ψ x, smallPolaronHamiltonian M ω T G ψ x⟫_ℂ
      = (smallPolaronEnergy M ω T G ψ : ℂ) := by
  have h : ∑ x, ∑ y, (T x y : ℂ) * ⟪ψ x, ψ y⟫_ℂ
      = ((∑ x, ∑ y, T x y * (⟪ψ x, ψ y⟫_ℂ).re : ℝ) : ℂ) := by
    symm
    rw [← Complex.conj_eq_iff_re.1 (show conj (∑ x, ∑ y, (T x y : ℂ) * ⟪ψ x, ψ y⟫_ℂ)
      = ∑ x, ∑ y, (T x y : ℂ) * ⟪ψ x, ψ y⟫_ℂ from ?_)]
    · simp only [Complex.re_sum, Complex.re_ofReal_mul]
    · simp only [map_sum, map_mul, Complex.conj_ofReal, inner_conj_symm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [hT]
  have h2 : ∀ x, ⟪ψ x, M.linearHamiltonian ω (fun j => (G x j : ℂ)) (ψ x)⟫_ℂ
      = ((⟪ψ x, M.linearHamiltonian ω (fun j => (G x j : ℂ)) (ψ x)⟫_ℂ).re : ℂ) := by
    intro x
    rw [M.inner_linearHamiltonian, Complex.ofReal_re]
  simp only [smallPolaronHamiltonian, inner_add_right, inner_neg_right, inner_sum,
    inner_smul_right, Finset.sum_add_distrib, Finset.sum_neg_distrib, h, smallPolaronEnergy,
    Complex.ofReal_add, Complex.ofReal_neg]
  rw [Finset.sum_congr rfl fun x _ => h2 x]
  simp only [Complex.ofReal_sum]

/-- **The lower bound** `E ≥ -(max_x Δ_x + λ)‖ψ‖²`, where `B` bounds the relaxation energies and
`λ` the hopping matrix. -/
theorem le_smallPolaronEnergy (hω : ∀ j, 0 < ω j) {B lam : ℝ}
    (hB : ∀ x, siteRelaxation ω G x ≤ B)
    (hlam : ∀ u : Λ → ℝ, ∑ x, ∑ y, u x * T x y * u y ≤ lam * ∑ x, u x ^ 2) (ψ : Λ → D) :
    -(B + lam) * ∑ x, ‖ψ x‖ ^ 2 ≤ smallPolaronEnergy M ω T G ψ := by
  have h1 := re_sum_inner_le_of_quadratic_le hlam ψ
  have h2 : -B * ∑ x, ‖ψ x‖ ^ 2
      ≤ ∑ x, (⟪ψ x, M.linearHamiltonian ω (fun j => (G x j : ℂ)) (ψ x)⟫_ℂ).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h := M.neg_relaxationEnergy_le (g := fun j => (G x j : ℂ)) hω (ψ x)
    rw [relaxationEnergy_ofReal] at h
    exact (mul_le_mul_of_nonneg_right (neg_le_neg (hB x)) (sq_nonneg _)).trans h
  have e : -(B + lam) * ∑ x, ‖ψ x‖ ^ 2
      = -B * ∑ x, ‖ψ x‖ ^ 2 - lam * ∑ x, ‖ψ x‖ ^ 2 := by ring
  rw [smallPolaronEnergy, e]
  linarith

/-! ### Upper bounds with explicit states -/

variable [DecidableEq Λ]

/-- The state `∑_x u_x δ_x ⊗ |-g_x/ω⟩` of Lang and Firsov: the electron at the site `x` carries its
own cloud of quanta. -/
noncomputable def langFirsovState (ω : κ → ℝ) (G : Λ → κ → ℝ) (u : Λ → ℝ) (x : Λ) :
    rapidStates κ :=
  (u x : ℂ) • coherentVector fun j => ((-(G x j / ω j) : ℝ) : ℂ)

/-- The product state `u ⊗ χ` with the coherent state `χ` of the amplitudes
`-∑_x u_x² g_{xj}/ω_j`. -/
noncomputable def productState (ω : κ → ℝ) (G : Λ → κ → ℝ) (u : Λ → ℝ) (x : Λ) :
    rapidStates κ :=
  (u x : ℂ) • coherentVector fun j => ((-((∑ y, u y ^ 2 * G y j) / ω j) : ℝ) : ℂ)

omit [Fintype Λ] [DecidableEq Λ] [DecidableEq κ] in
/-- `‖ψ_x‖² = u_x²` for the state of Lang and Firsov. -/
theorem norm_sq_langFirsovState (ω : κ → ℝ) (G : Λ → κ → ℝ) (u : Λ → ℝ) (x : Λ) :
    ‖langFirsovState ω G u x‖ ^ 2 = u x ^ 2 := by
  rw [langFirsovState, norm_smul, norm_coherentVector, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

omit [DecidableEq Λ] [DecidableEq κ] in
/-- `‖ψ_x‖² = u_x²` for the product state. -/
theorem norm_sq_productState (ω : κ → ℝ) (G : Λ → κ → ℝ) (u : Λ → ℝ) (x : Λ) :
    ‖productState ω G u x‖ ^ 2 = u x ^ 2 := by
  rw [productState, norm_smul, norm_coherentVector, mul_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]

omit [Fintype Λ] [DecidableEq Λ] in
/-- The energy of the lattice in a coherent state of real amplitudes `f`, with the electron at
rest. -/
private theorem re_inner_coherent (ω f g : κ → ℝ) :
    (⟪coherentVector fun j => (f j : ℂ), (numberModes κ).linearHamiltonian ω (fun j => (g j : ℂ))
        (coherentVector fun j => (f j : ℂ))⟫_ℂ).re
      = ∑ j, ω j * f j ^ 2 + 2 * ∑ j, g j * f j := by
  set χ := coherentVector fun j => (f j : ℂ) with hχ
  have h := isCoherent_coherentVector fun j => (f j : ℂ)
  rw [← hχ] at h
  have hn : ‖χ‖ = 1 := by rw [hχ, norm_coherentVector]
  have ha : ∀ j, ‖(numberModes κ).a j χ‖ ^ 2 = f j ^ 2 := fun j => by
    rw [h j, norm_smul, Complex.norm_real, hn, mul_one, Real.norm_eq_abs, sq_abs]
  have hb : ∀ j, (conj (g j : ℂ) * ⟪χ, (numberModes κ).a j χ⟫_ℂ).re = g j * f j := fun j => by
    rw [h j, inner_smul_right, inner_self_eq_norm_sq_to_K, hn, Complex.conj_ofReal]
    simp
  rw [(numberModes κ).inner_linearHamiltonian, Complex.ofReal_re]
  simp only [ha, hb]

omit [DecidableEq Λ] in
private theorem smallPolaronEnergy_smul (ω : κ → ℝ) (T : Λ → Λ → ℝ) (G : Λ → κ → ℝ)
    (u : Λ → ℝ) (f : Λ → κ → ℝ) :
    smallPolaronEnergy (numberModes κ) ω T G
        (fun x => (u x : ℂ) • coherentVector fun j => (f x j : ℂ))
      = -∑ x, ∑ y, u x * T x y * u y * Real.exp (-(∑ j, (f x j - f y j) ^ 2) / 2)
        + ∑ x, u x ^ 2 * (∑ j, ω j * f x j ^ 2 + 2 * ∑ j, G x j * f x j) := by
  have h1 : ∀ x y, (⟪(u x : ℂ) • coherentVector (fun j => (f x j : ℂ)),
        (u y : ℂ) • coherentVector (fun j => (f y j : ℂ))⟫_ℂ).re
      = u x * u y * Real.exp (-(∑ j, (f x j - f y j) ^ 2) / 2) := by
    intro x y
    rw [Submodule.coe_inner, Submodule.coe_smul, Submodule.coe_smul, inner_smul_left,
      inner_smul_right, ← Submodule.coe_inner, inner_coherentVector_real, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, mul_assoc]
  have h2 : ∀ x, (⟪(u x : ℂ) • coherentVector (fun j => (f x j : ℂ)),
        (numberModes κ).linearHamiltonian ω (fun j => (G x j : ℂ))
          ((u x : ℂ) • coherentVector (fun j => (f x j : ℂ)))⟫_ℂ).re
      = u x ^ 2 * (∑ j, ω j * f x j ^ 2 + 2 * ∑ j, G x j * f x j) := by
    intro x
    rw [map_smul, Submodule.coe_inner, Submodule.coe_smul, Submodule.coe_smul, inner_smul_left,
      inner_smul_right, ← Submodule.coe_inner, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul, re_inner_coherent, sq]
  rw [smallPolaronEnergy]
  simp only [h1, h2]
  congr 2
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

omit [DecidableEq Λ] in
/-- **The upper bound of Lang and Firsov**: the state of Lang and Firsov has the energy
`-∑ Δ_x u_x² - ∑_{x,y} u_x T_{xy} u_y e^{-‖h_x - h_y‖²/2}`, `h_x = g_x/ω`. -/
theorem smallPolaronEnergy_langFirsov (hω : ∀ j, ω j ≠ 0) (u : Λ → ℝ) :
    smallPolaronEnergy (numberModes κ) ω T G (langFirsovState ω G u)
      = -∑ x, siteRelaxation ω G x * u x ^ 2
        - ∑ x, ∑ y, u x * T x y * u y
          * Real.exp (-(∑ j, (G x j / ω j - G y j / ω j) ^ 2) / 2) := by
  have h := smallPolaronEnergy_smul (κ := κ) ω T G u fun x j => -(G x j / ω j)
  have e1 : ∀ x, ∑ j, ω j * (-(G x j / ω j)) ^ 2 + 2 * ∑ j, G x j * -(G x j / ω j)
      = -siteRelaxation ω G x := by
    intro x
    rw [siteRelaxation, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hω j
    field_simp
    ring
  have e2 : ∀ x y, ∑ j, (-(G x j / ω j) - -(G y j / ω j)) ^ 2
      = ∑ j, (G x j / ω j - G y j / ω j) ^ 2 := fun x y =>
    Finset.sum_congr rfl fun j _ => by ring
  simp only [e1, e2] at h
  have e3 : ∑ x, u x ^ 2 * -siteRelaxation ω G x = -∑ x, siteRelaxation ω G x * u x ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e3, neg_add_eq_sub] at h
  rw [show langFirsovState ω G u = fun x => (u x : ℂ)
    • coherentVector fun j => ((-(G x j / ω j) : ℝ) : ℂ) from rfl, h]

omit [DecidableEq Λ] in
/-- **The product state** has the energy `-⟨u, Tu⟩ - ∑_j (∑_x u_x² g_{xj})²/ω_j`. -/
theorem smallPolaronEnergy_product (hω : ∀ j, ω j ≠ 0) {u : Λ → ℝ} (hu : ∑ x, u x ^ 2 = 1) :
    smallPolaronEnergy (numberModes κ) ω T G (productState ω G u)
      = -∑ x, ∑ y, u x * T x y * u y - ∑ j, (∑ x, u x ^ 2 * G x j) ^ 2 / ω j := by
  set F : κ → ℝ := fun j => ∑ x, u x ^ 2 * G x j with hF
  have h := smallPolaronEnergy_smul (κ := κ) ω T G u fun _ j => -(F j / ω j)
  have e1 : ∑ x, u x ^ 2 * (∑ j, ω j * (-(F j / ω j)) ^ 2 + 2 * ∑ j, G x j * -(F j / ω j))
      = -∑ j, F j ^ 2 / ω j := by
    have e : ∑ x, u x ^ 2 * (∑ j, ω j * (-(F j / ω j)) ^ 2 + 2 * ∑ j, G x j * -(F j / ω j))
        = (∑ x, u x ^ 2) * (∑ j, ω j * (-(F j / ω j)) ^ 2)
          + 2 * ∑ j, F j * -(F j / ω j) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      congr 1
      rw [Finset.mul_sum]
      simp only [hF, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
    rw [e, hu, one_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hω j
    field_simp
    ring
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at h
  rw [e1] at h
  rw [show productState ω G u = fun x => (u x : ℂ)
    • coherentVector fun j => ((-(F j / ω j) : ℝ) : ℂ) from rfl, h, sub_eq_add_neg]

omit [DecidableEq Λ] in
/-- **No product state does better**: for every unit vector `χ` of the vibrations, `u ⊗ χ` has at
least the energy of the coherent state, `-⟨u, Tu⟩ - ∑_j (∑_x u_x² g_{xj})²/ω_j`. -/
theorem neg_le_smallPolaronEnergy_product (hω : ∀ j, 0 < ω j) {u : Λ → ℝ}
    (hu : ∑ x, u x ^ 2 = 1) {χ : D} (hχ : ‖χ‖ = 1) :
    -∑ x, ∑ y, u x * T x y * u y - ∑ j, (∑ x, u x ^ 2 * G x j) ^ 2 / ω j
      ≤ smallPolaronEnergy M ω T G (fun x => (u x : ℂ) • χ) := by
  set F : κ → ℝ := fun j => ∑ x, u x ^ 2 * G x j with hF
  have h1 : ∀ x y, (⟪(u x : ℂ) • χ, (u y : ℂ) • χ⟫_ℂ).re = u x * u y := by
    intro x y
    rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hχ, Complex.conj_ofReal]
    simp
  have h2 : ∀ x, (⟪(u x : ℂ) • χ,
        M.linearHamiltonian ω (fun j => (G x j : ℂ)) ((u x : ℂ) • χ)⟫_ℂ).re
      = u x ^ 2 * (∑ j, ω j * ‖M.a j χ‖ ^ 2 + 2 * ∑ j, G x j * (⟪χ, M.a j χ⟫_ℂ).re) := by
    intro x
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul, M.inner_linearHamiltonian, Complex.ofReal_re,
      sq]
    simp only [Complex.conj_ofReal, Complex.re_ofReal_mul]
  have h3 : ∑ x, u x ^ 2 * (∑ j, ω j * ‖M.a j χ‖ ^ 2 + 2 * ∑ j, G x j * (⟪χ, M.a j χ⟫_ℂ).re)
      = (⟪χ, M.linearHamiltonian ω (fun j => (F j : ℂ)) χ⟫_ℂ).re := by
    rw [M.inner_linearHamiltonian, Complex.ofReal_re]
    simp only [Complex.conj_ofReal, Complex.re_ofReal_mul, mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, hu, one_mul]
    congr 1
    simp only [hF, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
  have h4 := M.neg_relaxationEnergy_le (g := fun j => (F j : ℂ)) hω χ
  have h5 : relaxationEnergy ω (fun j => (F j : ℂ)) = ∑ j, F j ^ 2 / ω j := by
    simp only [relaxationEnergy, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h5, hχ, one_pow, mul_one] at h4
  have e : ∑ x, ∑ y, T x y * (u x * u y) = ∑ x, ∑ y, u x * T x y * u y :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [smallPolaronEnergy]
  simp only [h1, h2]
  rw [h3, e]
  linarith

/-! ### One mode at every site -/

/-- The coupling of the model with one mode per site: the electron at the site `x` couples to the
mode at `x` with the strength `g`. -/
def oneModeCoupling (g : ℝ) (x j : Λ) : ℝ := if x = j then g else 0

theorem siteRelaxation_oneModeCoupling (ω g : ℝ) (x : Λ) :
    siteRelaxation (fun _ => ω) (oneModeCoupling g) x = g ^ 2 / ω := by
  simp [siteRelaxation, oneModeCoupling, ite_pow, ite_div]

/-- **The hopping is reduced by `e^{-g²/ω²}`**: with one mode per site the state of Lang and Firsov
has the energy `-g²/ω ‖u‖² - ∑ u_x T_{xy} u_y s_{xy}` with `s_{xx} = 1` and
`s_{xy} = e^{-g²/ω²}` for `x ≠ y`. -/
theorem langFirsov_oneModePerSite {ω : ℝ} (hω : ω ≠ 0) (g : ℝ) (u : Λ → ℝ) :
    smallPolaronEnergy (numberModes Λ) (fun _ => ω) T (oneModeCoupling g)
        (langFirsovState (fun _ => ω) (oneModeCoupling g) u)
      = -(g ^ 2 / ω) * ∑ x, u x ^ 2
        - ∑ x, ∑ y, u x * T x y * u y * (if x = y then 1 else Real.exp (-(g ^ 2 / ω ^ 2))) := by
  rw [smallPolaronEnergy_langFirsov fun _ => hω]
  simp only [siteRelaxation_oneModeCoupling, ← Finset.mul_sum, neg_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  split_ifs with hxy
  · simp [hxy]
  have h : ∑ j, (oneModeCoupling g x j / ω - oneModeCoupling g y j / ω) ^ 2
      = 2 * (g ^ 2 / ω ^ 2) := by
    have e : ∀ j, (oneModeCoupling g x j / ω - oneModeCoupling g y j / ω) ^ 2
        = (if x = j then g ^ 2 / ω ^ 2 else 0) + (if y = j then g ^ 2 / ω ^ 2 else 0) := by
      intro j
      by_cases h1 : x = j
      · have h2 : y ≠ j := fun h2 => hxy (h1.trans h2.symm)
        simp [oneModeCoupling, h1, h2, div_pow]
      · by_cases h2 : y = j <;> simp [oneModeCoupling, h1, h2, div_pow]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  rw [h]
  congr 1
  ring

/-- **The product state with one mode per site** has the energy `-⟨u, Tu⟩ - (g²/ω) ∑ u_x⁴`. -/
theorem product_oneModePerSite {ω : ℝ} (hω : ω ≠ 0) (g : ℝ) {u : Λ → ℝ}
    (hu : ∑ x, u x ^ 2 = 1) :
    smallPolaronEnergy (numberModes Λ) (fun _ => ω) T (oneModeCoupling g)
        (productState (fun _ => ω) (oneModeCoupling g) u)
      = -∑ x, ∑ y, u x * T x y * u y - g ^ 2 / ω * ∑ x, u x ^ 4 := by
  rw [smallPolaronEnergy_product (fun _ => hω) hu, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [oneModeCoupling, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

end PhysicsMath.CondensedMatter.ElectronPhonon
