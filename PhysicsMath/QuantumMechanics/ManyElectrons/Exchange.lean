module

public import Mathlib.Analysis.Matrix.Order
public import PhysicsMath.QuantumMechanics.ManyElectrons.HartreeFock

/-!
# Exchange

The second term of the interaction energy of a Slater determinant, `-½ ∑ W |γ(x,y)|²`, has no
classical counterpart. The **exchange hole** of an electron contains exactly one electron:
`∑_y |γ(x,y)|² = γ(x,x)`. For a repulsion `W ≥ 0` exchange lowers the energy. Two electrons in
two different orbitals `a`, `b` have the interaction energy `J - K` if their spins are parallel
(triplet) and `J + K` if the spins form a singlet, with the Coulomb integral `J` and the exchange
integral `K`. For a repulsion that is positive semidefinite `K ≥ 0`, so the triplet is below the
singlet (Hund's rule, Heisenberg's exchange).

## Physical assumptions
Those of `Basic.lean`. For the two-electron states: `h` and `W` do not act on the spin, which is
the second component of the basis `X × Fin 2`. The energies of these two states are exact
expectation values; that they are eigenstates is not claimed.

## Main definitions
- `coulombIntegral W a b`, `exchangeIntegral W a b`
- `spinFree h`, `pairState F χ`: two electrons with the orbital part `F` and the spin part `χ`
- `singletState a b`, `tripletState a b`

## Main results
- `norm_densityMatrix_sq_le`: `|γ(x,y)|² ≤ γ(x,x) γ(y,y)`
- `sum_norm_sq_of_projection`: **the exchange hole contains one electron**
- `hartreeFockEnergy_le_hartree`: exchange lowers the energy
- `coulombIntegral_sub_exchangeIntegral`, `exchangeIntegral_le_coulombIntegral`,
  `exchangeIntegral_nonneg`
- `energy_singletState`, `energy_tripletState`, `energy_tripletState_le_singletState`

## References
- V. Fock, *Näherungsmethode zur Lösung des quantenmechanischen Mehrkörperproblems*,
  Z. Phys. 61, 126 (1930)
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §69
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.ManyElectrons

open Finset Matrix
open scoped ComplexConjugate ComplexOrder

variable {N : ℕ} {X : Type*} [Fintype X] {Φ : Matrix X (Fin N) ℂ} {γ h : Matrix X X ℂ}
  {W : X → X → ℝ} {a b : X → ℂ}

omit [Fintype X] in
/-- `|γ(x,y)|² ≤ γ(x,x) γ(y,y)`. -/
theorem norm_densityMatrix_sq_le (Φ : Matrix X (Fin N) ℂ) (x y : X) :
    ‖densityMatrix Φ x y‖ ^ 2 ≤ (densityMatrix Φ x x).re * (densityMatrix Φ y y).re := by
  have diag : ∀ x, (densityMatrix Φ x x).re = ∑ i, ‖Φ x i‖ ^ 2 := fun x => by
    rw [densityMatrix, Matrix.mul_apply, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have le : ‖densityMatrix Φ x y‖ ≤ ∑ i, ‖Φ x i‖ * ‖Φ y i‖ := by
    rw [densityMatrix, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ => ?_)
    rw [norm_mul, conjTranspose_apply, norm_star]
  rw [diag, diag]
  exact (pow_le_pow_left₀ (norm_nonneg _) le 2).trans (sum_mul_sq_le_sq_mul_sq _ _ _)

/-- **The exchange hole contains exactly one electron**: `∑_y |γ(x,y)|² = γ(x,x)` for a
projection `γ`. -/
theorem sum_norm_sq_of_projection (hγ : γ.IsHermitian) (h2 : γ * γ = γ) (x : X) :
    ∑ y, ‖γ x y‖ ^ 2 = (γ x x).re := by
  conv_rhs => rw [← h2]
  rw [Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← hγ.apply y x, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
    Complex.ofReal_re]

/-- The interaction energy of a Hermitian density matrix: direct minus exchange term. -/
theorem exchangeForm_re_of_isHermitian (hγ : γ.IsHermitian) (W : X → X → ℝ) :
    (exchangeForm W γ γ).re
      = ∑ x, ∑ y, W x y * ((γ x x).re * (γ y y).re - ‖γ x y‖ ^ 2) := by
  simp only [exchangeForm, Complex.re_sum, Complex.re_ofReal_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have real : ∀ z, (γ z z).im = 0 := fun z => Complex.conj_eq_iff_im.1 (hγ.apply z z)
  rw [← hγ.apply y x, Complex.star_def, Complex.mul_conj', Complex.sub_re, Complex.mul_re,
    real x, ← Complex.ofReal_pow, Complex.ofReal_re, zero_mul, sub_zero]

/-- **Exchange lowers the energy** of a repulsive interaction. -/
theorem hartreeFockEnergy_le_hartree (hγ : γ.IsHermitian) (hW : ∀ x y, 0 ≤ W x y) :
    hartreeFockEnergy h W γ
      ≤ (trace (h * γ)).re + (∑ x, ∑ y, W x y * ((γ x x).re * (γ y y).re)) / 2 := by
  rw [hartreeFockEnergy, exchangeForm_re_of_isHermitian hγ]
  gcongr with x _ y _
  · exact hW x y
  · exact sub_le_self _ (sq_nonneg _)

/-! ### Coulomb and exchange integrals -/

/-- The **Coulomb integral** `J = ∑ W(x,y) |a(x)|² |b(y)|²`. -/
noncomputable def coulombIntegral (W : X → X → ℝ) (a b : X → ℂ) : ℝ :=
  ∑ x, ∑ y, W x y * (‖a x‖ ^ 2 * ‖b y‖ ^ 2)

/-- The **exchange integral** `K = ∑ W(x,y) ā(x) b̄(y) b(x) a(y)`. -/
noncomputable def exchangeIntegral (W : X → X → ℝ) (a b : X → ℂ) : ℝ :=
  (∑ x, ∑ y, (W x y : ℂ) * (conj (a x) * conj (b y) * b x * a y)).re

/-- For a symmetric repulsion the exchange integral is real. -/
theorem coe_exchangeIntegral (hW : ∀ x y, W x y = W y x) (a b : X → ℂ) :
    (exchangeIntegral W a b : ℂ)
      = ∑ x, ∑ y, (W x y : ℂ) * (conj (a x) * conj (b y) * b x * a y) := by
  refine Complex.conj_eq_iff_re.1 ?_
  simp only [map_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [hW y x]
  ring

theorem coulombIntegral_comm (hW : ∀ x y, W x y = W y x) (a b : X → ℂ) :
    coulombIntegral W a b = coulombIntegral W b a := by
  unfold coulombIntegral
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hW y x, mul_comm (‖a y‖ ^ 2)]

theorem exchangeIntegral_comm (hW : ∀ x y, W x y = W y x) (a b : X → ℂ) :
    exchangeIntegral W a b = exchangeIntegral W b a := by
  unfold exchangeIntegral
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [hW y x]
  ring

/-- `J - K = ½ ∑ W(x,y) |a(x) b(y) - b(x) a(y)|²`. -/
theorem coulombIntegral_sub_exchangeIntegral (hW : ∀ x y, W x y = W y x) (a b : X → ℂ) :
    coulombIntegral W a b - exchangeIntegral W a b
      = (∑ x, ∑ y, W x y * ‖a x * b y - b x * a y‖ ^ 2) / 2 := by
  have expand : ∀ x y, W x y * ‖a x * b y - b x * a y‖ ^ 2
      = W x y * (‖a x‖ ^ 2 * ‖b y‖ ^ 2) + W x y * (‖b x‖ ^ 2 * ‖a y‖ ^ 2)
        - ((W x y : ℂ) * (conj (a x) * conj (b y) * b x * a y)).re
        - ((W x y : ℂ) * (conj (b x) * conj (a y) * a x * b y)).re := fun x y => by
    simp only [Complex.sq_norm, Complex.normSq_sub, map_mul, Complex.re_ofReal_mul]
    have e : (a x * b y * (conj (b x) * conj (a y))).re
        = (conj (a x) * conj (b y) * b x * a y).re := by
      rw [← Complex.conj_re]
      simp only [map_mul, Complex.conj_conj]
      congr 1
      ring
    have e' : (conj (b x) * conj (a y) * a x * b y).re
        = (conj (a x) * conj (b y) * b x * a y).re := by
      rw [← e]
      congr 1
      ring
    rw [e, e']
    ring
  have h1 : ∑ x, ∑ y, W x y * ‖a x * b y - b x * a y‖ ^ 2
      = coulombIntegral W a b + coulombIntegral W b a - exchangeIntegral W a b
        - exchangeIntegral W b a := by
    simp only [expand, sum_sub_distrib, sum_add_distrib, coulombIntegral, exchangeIntegral,
      Complex.re_sum]
  rw [h1, coulombIntegral_comm hW b a, exchangeIntegral_comm hW b a]
  ring

/-- `K ≤ J` for a repulsive interaction. -/
theorem exchangeIntegral_le_coulombIntegral (hW : ∀ x y, W x y = W y x)
    (h0 : ∀ x y, 0 ≤ W x y) (a b : X → ℂ) :
    exchangeIntegral W a b ≤ coulombIntegral W a b := by
  have := coulombIntegral_sub_exchangeIntegral hW a b
  have : 0 ≤ ∑ x, ∑ y, W x y * ‖a x * b y - b x * a y‖ ^ 2 :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (h0 x y) (sq_nonneg _)
  linarith

/-- **The exchange integral of a positive semidefinite interaction is nonnegative.** -/
theorem exchangeIntegral_nonneg (hW : (Matrix.of fun x y => (W x y : ℂ)).PosSemidef)
    (a b : X → ℂ) : 0 ≤ exchangeIntegral W a b := by
  have := hW.re_dotProduct_nonneg fun y => conj (b y) * a y
  refine this.trans_eq (congrArg Complex.re ?_)
  simp only [dotProduct, mulVec, Pi.star_apply, of_apply, star_mul', Complex.star_def,
    Complex.conj_conj, mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-! ### Two electrons with spin -/

/-- A one-particle Hamiltonian that does not act on the spin. -/
def spinFree (h : Matrix X X ℂ) : Matrix (X × Fin 2) (X × Fin 2) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then h p.1 q.1 else 0

/-- Two electrons with the orbital wave function `F` and the spin wave function `χ`. -/
def pairState (F : X → X → ℂ) (χ : Fin 2 → Fin 2 → ℂ) (c : Fin 2 → X × Fin 2) : ℂ :=
  F (c 0).1 (c 1).1 * χ (c 0).2 (c 1).2

private theorem sum_pair (f : (Fin 2 → X × Fin 2) → ℂ) :
    ∑ c, f c = ∑ s, ∑ t, ∑ x, ∑ y, f ![(x, s), (y, t)] := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv (X × Fin 2)).symm f, Fintype.sum_prod_type,
    Fintype.sum_prod_type_right]
  refine sum_congr rfl fun s _ => ?_
  simp only [Fintype.sum_prod_type_right (γ := ℂ) (α₁ := X) (α₂ := Fin 2)]
  rw [sum_comm]
  rfl

/-- The energy of two electrons with a product of orbital and spin wave functions. -/
private theorem sum_energy_pairState [DecidableEq X] (hW : ∀ x y, W x y = W y x)
    (F : X → X → ℂ) (χ : Fin 2 → Fin 2 → ℂ) :
    ∑ c, conj (pairState F χ c)
        * hamiltonian (spinFree h) (fun p q => W p.1 q.1) (pairState F χ) c
      = (∑ s, ∑ t, conj (χ s t) * χ s t)
        * ∑ x, ∑ y, conj (F x y)
          * (∑ z, h x z * F z y + ∑ z, h y z * F x z + W x y * F x y) := by
  rw [sum_pair, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have H : hamiltonian (spinFree h) (fun p q => W p.1 q.1) (pairState F χ) ![(x, s), (y, t)]
      = χ s t * (∑ z, h x z * F z y + ∑ z, h y z * F x z + W x y * F x y) := by
    have I : interaction (fun p q : X × Fin 2 => W p.1 q.1) ![(x, s), (y, t)] = W x y := by
      have e0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
      have e1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
      rw [interaction, Fin.sum_univ_two, e0, e1, sum_singleton, sum_singleton]
      simp only [cons_val_zero, cons_val_one]
      rw [hW y x]
      ring
    have h0 : ∑ q, spinFree h (x, s) q
        * pairState F χ (Function.update ![(x, s), (y, t)] 0 q)
        = χ s t * ∑ z, h x z * F z y := by
      rw [Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      simp only [spinFree, of_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true,
        pairState, Function.update_self, ne_eq, one_ne_zero, not_false_eq_true,
        Function.update_of_ne, cons_val_one, cons_val_zero]
      ring
    have h1 : ∑ q, spinFree h (y, t) q
        * pairState F χ (Function.update ![(x, s), (y, t)] 1 q)
        = χ s t * ∑ z, h y z * F x z := by
      rw [Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      simp only [spinFree, of_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true,
        pairState, Function.update_self, ne_eq, zero_ne_one, not_false_eq_true,
        Function.update_of_ne, cons_val_zero]
      ring
    have P : pairState F χ ![(x, s), (y, t)] = F x y * χ s t := rfl
    rw [hamiltonian, Fin.sum_univ_two]
    simp only [cons_val_zero, cons_val_one]
    rw [h0, h1, I, P]
    ring
  have P : pairState F χ ![(x, s), (y, t)] = F x y * χ s t := rfl
  rw [H, P, map_mul]
  ring

/-- The matrix element between the products `a ⊗ b` and `c ⊗ d` of orbitals. -/
private theorem sum_orbital_product (h : Matrix X X ℂ) (W : X → X → ℝ) (a b c d : X → ℂ) :
    ∑ x, ∑ y, conj (a x * b y)
        * (∑ z, h x z * (c z * d y) + ∑ z, h y z * (c x * d z) + W x y * (c x * d y))
      = (star a ⬝ᵥ (h *ᵥ c)) * (star b ⬝ᵥ d) + (star a ⬝ᵥ c) * (star b ⬝ᵥ (h *ᵥ d))
        + ∑ x, ∑ y, (W x y : ℂ) * (conj (a x) * conj (b y) * c x * d y) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def]
  rw [sum_mul_sum, sum_mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  have e1 : ∑ z, h x z * (c z * d y) = (∑ z, h x z * c z) * d y := by
    rw [sum_mul]
    exact sum_congr rfl fun z _ => by ring
  have e2 : ∑ z, h y z * (c x * d z) = c x * ∑ z, h y z * d z := by
    rw [mul_sum]
    exact sum_congr rfl fun z _ => by ring
  rw [e1, e2, map_mul]
  ring

/-- The orbital part `(a(x) b(y) + e b(x) a(y))/√2`. -/
noncomputable def pairOrbital (a b : X → ℂ) (e : ℝ) (x y : X) : ℂ :=
  (a x * b y + e * (b x * a y)) / √2

private theorem sqrt_two_mul_self : (√2 : ℂ) * √2 = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]

/-- The energy of the orbital wave function of two orthonormal orbitals. -/
private theorem sum_pairOrbital (hW : ∀ x y, W x y = W y x) (ha : star a ⬝ᵥ a = 1)
    (hb : star b ⬝ᵥ b = 1) (hab : star a ⬝ᵥ b = 0) (e : ℝ) (he : e ^ 2 = 1) :
    ∑ x, ∑ y, conj (pairOrbital a b e x y)
        * (∑ z, h x z * pairOrbital a b e z y + ∑ z, h y z * pairOrbital a b e x z
          + W x y * pairOrbital a b e x y)
      = star a ⬝ᵥ (h *ᵥ a) + star b ⬝ᵥ (h *ᵥ b)
        + coulombIntegral W a b + e * exchangeIntegral W a b := by
  have hba : star b ⬝ᵥ a = 0 := by
    have := congrArg star hab
    rwa [star_dotProduct, star_star, star_zero] at this
  have split : ∀ x y, conj (pairOrbital a b e x y)
      * (∑ z, h x z * pairOrbital a b e z y + ∑ z, h y z * pairOrbital a b e x z
          + W x y * pairOrbital a b e x y)
      = (conj (a x * b y) * (∑ z, h x z * (a z * b y) + ∑ z, h y z * (a x * b z)
            + W x y * (a x * b y))
          + e * (conj (a x * b y) * (∑ z, h x z * (b z * a y) + ∑ z, h y z * (b x * a z)
            + W x y * (b x * a y)))
          + e * (conj (b x * a y) * (∑ z, h x z * (a z * b y) + ∑ z, h y z * (a x * b z)
            + W x y * (a x * b y)))
          + (e : ℂ) ^ 2 * (conj (b x * a y) * (∑ z, h x z * (b z * a y)
            + ∑ z, h y z * (b x * a z) + W x y * (b x * a y)))) / 2 := by
    intro x y
    have s1 : ∑ z, h x z * pairOrbital a b e z y
        = (∑ z, h x z * (a z * b y) + e * ∑ z, h x z * (b z * a y)) / √2 := by
      rw [mul_sum, ← sum_add_distrib, sum_div]
      exact sum_congr rfl fun z _ => by rw [pairOrbital]; ring
    have s2 : ∑ z, h y z * pairOrbital a b e x z
        = (∑ z, h y z * (a x * b z) + e * ∑ z, h y z * (b x * a z)) / √2 := by
      rw [mul_sum, ← sum_add_distrib, sum_div]
      exact sum_congr rfl fun z _ => by rw [pairOrbital]; ring
    rw [s1, s2, ← sqrt_two_mul_self, pairOrbital, map_div₀, Complex.conj_ofReal, map_add,
      map_mul _ (e : ℂ), Complex.conj_ofReal]
    ring
  have e2 : (e : ℂ) ^ 2 = 1 := by exact_mod_cast he
  have J : ∀ a b : X → ℂ, ∑ x, ∑ y, (W x y : ℂ) * (conj (a x) * conj (b y) * a x * b y)
      = coulombIntegral W a b := fun a b => by
    simp only [coulombIntegral, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
      ← Complex.conj_mul']
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simp only [split, ← sum_div, sum_add_distrib, ← mul_sum, sum_orbital_product, ha, hb, hab,
    hba, J, ← coe_exchangeIntegral hW]
  rw [e2, coulombIntegral_comm hW b a, exchangeIntegral_comm hW b a]
  ring

/-- The **singlet** of the orbitals `a` and `b`: symmetric in space, antisymmetric in spin. -/
noncomputable def singletState (a b : X → ℂ) : (Fin 2 → X × Fin 2) → ℂ :=
  pairState (pairOrbital a b 1) fun s t => (![![0, 1], ![-1, 0]] s t : ℂ) / √2

/-- The **triplet** state of the orbitals `a` and `b` with both spins up: antisymmetric in
space, symmetric in spin. -/
noncomputable def tripletState (a b : X → ℂ) : (Fin 2 → X × Fin 2) → ℂ :=
  pairState (pairOrbital a b (-1)) fun s t => ![![1, 0], ![0, 0]] s t

omit [Fintype X] in
private theorem isAntisymmetric_pairState {F : X → X → ℂ} {χ : Fin 2 → Fin 2 → ℂ} {e : ℂ}
    (hF : ∀ x y, F y x = e * F x y) (hχ : ∀ s t, χ t s = -e * χ s t) (he : e * e = 1) :
    IsAntisymmetric (pairState F χ) := by
  intro i j hij c
  have h0 : Equiv.swap i j 0 = 1 := by revert hij; revert i j; decide
  have h1 : Equiv.swap i j 1 = 0 := by revert hij; revert i j; decide
  simp only [pairState, Function.comp_apply, h0, h1]
  rw [hF, hχ]
  linear_combination -(F (c 0).1 (c 1).1 * χ (c 0).2 (c 1).2) * he

omit [Fintype X] in
private theorem pairOrbital_swap (a b : X → ℂ) {e : ℝ} (he : e ^ 2 = 1) (x y : X) :
    pairOrbital a b e y x = e * pairOrbital a b e x y := by
  have e2 : (e : ℂ) ^ 2 = 1 := by exact_mod_cast he
  unfold pairOrbital
  linear_combination -(b x * a y / √2) * e2

omit [Fintype X] in
theorem isAntisymmetric_singletState (a b : X → ℂ) : IsAntisymmetric (singletState a b) := by
  refine isAntisymmetric_pairState (e := 1) (fun x y => ?_) (fun s t => ?_) (one_mul 1)
  · simpa using pairOrbital_swap a b (one_pow 2) x y
  · fin_cases s <;> fin_cases t <;> simp [neg_div]

omit [Fintype X] in
theorem isAntisymmetric_tripletState (a b : X → ℂ) : IsAntisymmetric (tripletState a b) := by
  refine isAntisymmetric_pairState (e := -1) (fun x y => ?_) (fun s t => ?_) (by ring)
  · simpa using pairOrbital_swap a b (e := -1) (by ring) x y
  · fin_cases s <;> fin_cases t <;> simp

private theorem spin_norm_singlet :
    ∑ s : Fin 2, ∑ t : Fin 2, conj ((![![0, 1], ![-1, 0]] s t : ℂ) / √2)
      * ((![![0, 1], ![-1, 0]] s t : ℂ) / √2) = 1 := by
  simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, map_div₀, Complex.conj_ofReal,
    map_zero, map_one, map_neg, div_mul_div_comm, sqrt_two_mul_self]
  norm_num

private theorem spin_norm_triplet :
    ∑ s : Fin 2, ∑ t : Fin 2, conj (![![1, 0], ![0, 0]] s t : ℂ)
      * (![![1, 0], ![0, 0]] s t : ℂ) = 1 := by
  simp [Fin.sum_univ_two]

variable [DecidableEq X]

/-- **The energy of the singlet**: `h_aa + h_bb + J + K`. -/
theorem energy_singletState (hW : ∀ x y, W x y = W y x) (ha : star a ⬝ᵥ a = 1)
    (hb : star b ⬝ᵥ b = 1) (hab : star a ⬝ᵥ b = 0) :
    energy (spinFree h) (fun p q => W p.1 q.1) (singletState a b)
      = (star a ⬝ᵥ (h *ᵥ a)).re + (star b ⬝ᵥ (h *ᵥ b)).re
        + coulombIntegral W a b + exchangeIntegral W a b := by
  rw [energy, singletState, sum_energy_pairState hW, spin_norm_singlet, one_mul,
    sum_pairOrbital hW ha hb hab 1 (one_pow 2)]
  simp

/-- **The energy of the triplet**: `h_aa + h_bb + J - K`. -/
theorem energy_tripletState (hW : ∀ x y, W x y = W y x) (ha : star a ⬝ᵥ a = 1)
    (hb : star b ⬝ᵥ b = 1) (hab : star a ⬝ᵥ b = 0) :
    energy (spinFree h) (fun p q => W p.1 q.1) (tripletState a b)
      = (star a ⬝ᵥ (h *ᵥ a)).re + (star b ⬝ᵥ (h *ᵥ b)).re
        + coulombIntegral W a b - exchangeIntegral W a b := by
  rw [energy, tripletState, sum_energy_pairState hW, spin_norm_triplet, one_mul,
    sum_pairOrbital hW ha hb hab (-1) (by ring)]
  simp [sub_eq_add_neg]

/-- **The triplet lies below the singlet** (Hund, Heisenberg). -/
theorem energy_tripletState_le_singletState (hW : ∀ x y, W x y = W y x)
    (hP : (Matrix.of fun x y => (W x y : ℂ)).PosSemidef) (ha : star a ⬝ᵥ a = 1)
    (hb : star b ⬝ᵥ b = 1) (hab : star a ⬝ᵥ b = 0) :
    energy (spinFree h) (fun p q => W p.1 q.1) (tripletState a b)
      ≤ energy (spinFree h) (fun p q => W p.1 q.1) (singletState a b) := by
  rw [energy_tripletState hW ha hb hab, energy_singletState hW ha hb hab]
  linarith [exchangeIntegral_nonneg hP a b]

end PhysicsMath.QuantumMechanics.ManyElectrons
