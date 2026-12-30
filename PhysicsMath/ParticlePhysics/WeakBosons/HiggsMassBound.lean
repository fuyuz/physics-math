module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PhysicsMath.ParticlePhysics.Electroweak.Masses
public import PhysicsMath.ParticlePhysics.WeakBosons.Unitarity

/-!
# The bound of Lee, Quigg and Thacker on the mass of the Higgs boson

The Higgs doublet has four real components `w`, and its potential is `(λ/4)(|w|² - v²)²`. At
energies far above all masses the longitudinal W and Z bosons and the Higgs boson scatter like
these components (the equivalence theorem), with the amplitude of lowest order given by the fourth
derivative of the potential, `M(ab → cd) = -2λ (δ_ab δ_cd + δ_ac δ_bd + δ_ad δ_bc)`. The largest
partial wave is that of the state `½ ∑_a |aa⟩`, `a₀ = -3λ/(8π) = -3G m_H²/(8√2 π)`.

## Physical assumptions
The potential of `Electroweak/`; **the equivalence theorem** (Cornwall, Levin, Tiktopoulos; Lee,
Quigg, Thacker), an input that is not derived: `highEnergyAmplitude` is the amplitude of the
longitudinal vector bosons and the Higgs boson for `s ≫ m_H², m_W², m_Z²`; lowest order; and
the conservation of probability, in one of the two forms below. The states of two bosons are
symmetric: a state is a unit vector `x_ab`, and the amplitude between states is
`½ ∑ x_ab M(ab → cd) x_cd`, so that for two equal particles `|aa⟩` carries the factor `1/√2`.

The criterion of Lee, Quigg and Thacker is `|a₀| ≤ 1` for the value of lowest order; it gives
`m_H² ≤ 8√2 π/(3G)`. The stronger criterion `|a₀| ≤ ½` follows if the value of lowest order is the
real part of an exact partial wave, and gives half of that bound.

## Main definitions
- `quarticPotential`, `doubletOfReal`, `fieldDerivative`
- `highEnergyAmplitude`, `channelMatrix`, `singletState`

## Main results
- `higgsPotential_doubletOfReal`, `fourth_fieldDerivative_quarticPotential`,
  `highEnergyAmplitude_eq_neg_fourth_derivative`: **the amplitude from the potential**
- `channelMatrix_mulVec_singletState`, `abs_expectation_channelMatrix_le`: **the largest
  channel**
- `higgs_mass_bound`: `|a₀| ≤ 1` gives `m_H² ≤ 8√2 π/(3G)`
- `higgs_mass_bound_of_unitary`: a unitary `S` matrix gives `m_H² ≤ 4√2 π/(3G)`

## References
- B. W. Lee, C. Quigg, H. B. Thacker, *Strength of Weak Interactions at Very High Energies and the
  Higgs Boson Mass*, Phys. Rev. Lett. **38**, 883 (1977); *Weak interactions at very high
  energies: The role of the Higgs-boson mass*, Phys. Rev. D **16**, 1519 (1977)
- J. M. Cornwall, D. N. Levin, G. Tiktopoulos, *Derivation of gauge invariance from high-energy
  unitarity bounds on the S matrix*, Phys. Rev. D **10**, 1145 (1974)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.WeakBosons

open Matrix Complex Real PhysicsMath.ParticlePhysics.DecaysAndCollisions
  PhysicsMath.ParticlePhysics.Electroweak

/-! ### The potential of the four real components -/

/-- The potential `(λ/4)(∑ w_a² - v²)²` of four real fields. -/
noncomputable def quarticPotential (lam v : ℝ) (w : Fin 4 → ℝ) : ℝ :=
  lam / 4 * (∑ i, w i ^ 2 - v ^ 2) ^ 2

/-- The doublet with the real components `w`. -/
noncomputable def doubletOfReal (w : Fin 4 → ℝ) : Doublet :=
  !₂[((w 0 : ℂ) + w 1 * I) / (√2 : ℝ), ((w 2 : ℂ) + w 3 * I) / (√2 : ℝ)]

/-- It is the Higgs potential of `Electroweak/`. -/
theorem higgsPotential_doubletOfReal (lam v : ℝ) (w : Fin 4 → ℝ) :
    higgsPotential lam v (doubletOfReal w) = quarticPotential lam v w := by
  have h2 : √2 * √2 = (2 : ℝ) := mul_self_sqrt zero_le_two
  have h : ∀ a b : ℝ, normSq (((a : ℂ) + b * I) / (√2 : ℝ)) = (a ^ 2 + b ^ 2) / 2 := fun a b => by
    rw [normSq_div, normSq_add_mul_I, normSq_ofReal, h2]
  have h0 : doubletOfReal w 0 = ((w 0 : ℂ) + w 1 * I) / (√2 : ℝ) := rfl
  have h1 : doubletOfReal w 1 = ((w 2 : ℂ) + w 3 * I) / (√2 : ℝ) := rfl
  rw [higgsPotential, quarticPotential, norm_sq_doublet, h0, h1, h, h, Fin.sum_univ_four]
  ring

/-- The vacuum of `Electroweak/` has the third component `v`. -/
theorem doubletOfReal_vacuum (v : ℝ) : doubletOfReal (Pi.single 2 v) = vacuum v := by
  ext i
  fin_cases i <;> simp [doubletOfReal, vacuum]

/-- The partial derivative with respect to the field component `a`. -/
noncomputable def fieldDerivative (f : (Fin 4 → ℝ) → ℝ) (a : Fin 4) (w : Fin 4 → ℝ) : ℝ :=
  deriv (fun t : ℝ => f (w + Pi.single a t)) 0

private theorem hasDerivAt_component (w : Fin 4 → ℝ) (a i : Fin 4) :
    HasDerivAt (fun t : ℝ => (w + Pi.single a t : Fin 4 → ℝ) i)
      ((Pi.single a 1 : Fin 4 → ℝ) i) 0 :=
  (hasDerivAt_pi.1 ((hasDerivAt_single (𝕜 := ℝ) a 0).const_add w)) i

private theorem hasDerivAt_sum_sq (w : Fin 4 → ℝ) (a : Fin 4) :
    HasDerivAt (fun t : ℝ => ∑ i, (w + Pi.single a t : Fin 4 → ℝ) i ^ 2) (2 * w a) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    fun i _ => (hasDerivAt_component w a i).fun_pow 2
  refine h.congr_deriv ?_
  simp [Pi.single_apply]

/-- The Kronecker delta of the field components. -/
private noncomputable def kd (a b : Fin 4) : ℝ := (Pi.single b 1 : Fin 4 → ℝ) a

private theorem kd_eq (a b : Fin 4) : kd a b = if a = b then 1 else 0 := Pi.single_apply _ _ _

private theorem fieldDerivative_one (lam v : ℝ) (d : Fin 4) :
    fieldDerivative (quarticPotential lam v) d
      = fun w => lam * (∑ i, w i ^ 2 - v ^ 2) * w d := by
  funext w
  have h := (((hasDerivAt_sum_sq w d).sub_const (v ^ 2)).fun_pow 2).const_mul (lam / 4)
  refine (h.congr_deriv ?_).deriv
  simp only [Pi.single_zero, add_zero]
  push_cast
  ring

private theorem fieldDerivative_two (lam v : ℝ) (c d : Fin 4) :
    fieldDerivative (fieldDerivative (quarticPotential lam v) d) c
      = fun w => lam * (2 * w c * w d + (∑ i, w i ^ 2 - v ^ 2) * kd d c) := by
  funext w
  rw [fieldDerivative_one]
  have h := (((hasDerivAt_sum_sq w c).sub_const (v ^ 2)).const_mul lam).fun_mul
    (hasDerivAt_component w c d)
  refine (h.congr_deriv ?_).deriv
  simp only [Pi.single_zero, add_zero, kd]
  ring

private theorem fieldDerivative_three (lam v : ℝ) (b c d : Fin 4) :
    fieldDerivative (fieldDerivative (fieldDerivative (quarticPotential lam v) d) c) b
      = fun w => 2 * lam * (kd c b * w d + w c * kd d b + w b * kd d c) := by
  funext w
  rw [fieldDerivative_two]
  have h := ((((hasDerivAt_component w b c).const_mul 2).fun_mul (hasDerivAt_component w b d))
    |>.fun_add (((hasDerivAt_sum_sq w b).sub_const (v ^ 2)).mul_const (kd d c))).const_mul lam
  refine (h.congr_deriv ?_).deriv
  simp only [Pi.single_zero, add_zero, kd]
  ring

/-- **The fourth derivative of the potential** is constant:
`2λ (δ_ab δ_cd + δ_ac δ_bd + δ_ad δ_bc)`. -/
theorem fourth_fieldDerivative_quarticPotential (lam v : ℝ) (a b c d : Fin 4) (w : Fin 4 → ℝ) :
    fieldDerivative (fieldDerivative (fieldDerivative (fieldDerivative
        (quarticPotential lam v) d) c) b) a w
      = 2 * lam * ((if a = b then 1 else 0) * (if c = d then 1 else 0)
        + (if a = c then 1 else 0) * (if b = d then 1 else 0)
        + (if a = d then 1 else 0) * (if b = c then 1 else 0)) := by
  rw [fieldDerivative_three]
  have h := ((((hasDerivAt_component w a d).const_mul (kd c b)).fun_add
    ((hasDerivAt_component w a c).mul_const (kd d b))).fun_add
    ((hasDerivAt_component w a b).mul_const (kd d c))).const_mul (2 * lam)
  refine (h.congr_deriv ?_).deriv
  change 2 * lam * (kd c b * kd d a + kd c a * kd d b + kd b a * kd d c) = _
  simp only [kd_eq, eq_comm (a := b) (b := a), eq_comm (a := c) (b := a),
    eq_comm (a := d) (b := a), eq_comm (a := c) (b := b), eq_comm (a := d) (b := b),
    eq_comm (a := d) (b := c)]
  ring

/-- At the vacuum only the third component, the Higgs boson, has a mass:
`∂_a ∂_b V = 2λv² δ_a2 δ_b2`, so that `m_H² = 2λv²`. -/
theorem second_fieldDerivative_vacuum (lam v : ℝ) (a b : Fin 4) :
    fieldDerivative (fieldDerivative (quarticPotential lam v) b) a (Pi.single 2 v)
      = if a = 2 ∧ b = 2 then 2 * lam * v ^ 2 else 0 := by
  have h : ∑ i, (Pi.single 2 v : Fin 4 → ℝ) i ^ 2 = v ^ 2 := by
    simp [Fin.sum_univ_four]
  rw [fieldDerivative_two]
  beta_reduce
  rw [h, sub_self, zero_mul, add_zero]
  simp only [Pi.single_apply]
  by_cases ha : a = 2 <;> by_cases hb : b = 2 <;> simp [ha, hb]
  ring

/-! ### The amplitude and the channels -/

/-- **The amplitude `ab → cd` at high energy**, `-2λ (δ_ab δ_cd + δ_ac δ_bd + δ_ad δ_bc)`: by
the equivalence theorem that of the longitudinal vector bosons and the Higgs boson. -/
noncomputable def highEnergyAmplitude (lam : ℝ) (a b c d : Fin 4) : ℝ :=
  -(2 * lam * ((if a = b then 1 else 0) * (if c = d then 1 else 0)
    + (if a = c then 1 else 0) * (if b = d then 1 else 0)
    + (if a = d then 1 else 0) * (if b = c then 1 else 0)))

/-- It is the contact vertex of the potential, minus its fourth derivative. -/
theorem highEnergyAmplitude_eq_neg_fourth_derivative (lam v : ℝ) (a b c d : Fin 4)
    (w : Fin 4 → ℝ) :
    highEnergyAmplitude lam a b c d
      = -fieldDerivative (fieldDerivative (fieldDerivative (fieldDerivative
        (quarticPotential lam v) d) c) b) a w := by
  rw [fourth_fieldDerivative_quarticPotential, highEnergyAmplitude]

/-- The matrix of the partial waves `l = 0` between the states of two bosons: the amplitude, with
the factor `½` of the symmetric states, divided by `16π`. -/
noncomputable def channelMatrix (lam : ℝ) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ :=
  of fun x y => highEnergyAmplitude lam x.1 x.2 y.1 y.2 / (32 * π)

/-- The partial wave between two states: the amplitude `½ ∑ x M y` is isotropic. -/
theorem isSWave_channel_iff (lam : ℝ) (x y : Fin 4 × Fin 4 → ℝ) (a : ℝ) :
    IsSWave (fun _ => 2⁻¹ * ∑ i, ∑ j, x i * highEnergyAmplitude lam i.1 i.2 j.1 j.2 * y j) a
      ↔ a = x ⬝ᵥ channelMatrix lam *ᵥ y := by
  have h : 2⁻¹ * (∑ i, ∑ j, x i * highEnergyAmplitude lam i.1 i.2 j.1 j.2 * y j) / (16 * π)
      = x ⬝ᵥ channelMatrix lam *ᵥ y := by
    simp only [dotProduct, mulVec, channelMatrix, of_apply, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [isSWave_const_iff, h]

/-- The matrix applied to a state: `-(λ/(16π)) (δ_ab tr y + y_ab + y_ba)`. -/
theorem channelMatrix_mulVec (lam : ℝ) (y : Fin 4 × Fin 4 → ℝ) (i : Fin 4 × Fin 4) :
    (channelMatrix lam *ᵥ y) i = -(lam / (16 * π))
      * ((if i.1 = i.2 then ∑ c, y (c, c) else 0) + y (i.1, i.2) + y (i.2, i.1)) := by
  obtain ⟨a, b⟩ := i
  have h : ∀ c d : Fin 4, highEnergyAmplitude lam a b c d / (32 * π) * y (c, d)
      = -(lam / (16 * π)) * ((if a = b then (if c = d then y (c, d) else 0) else 0)
        + (if a = c then (if b = d then y (c, d) else 0) else 0)
        + (if a = d then (if b = c then y (c, d) else 0) else 0)) := by
    intro c d
    have := pi_ne_zero
    unfold highEnergyAmplitude
    split_ifs <;> ring
  simp only [mulVec, dotProduct, channelMatrix, of_apply, Fintype.sum_prod_type, h,
    ← Finset.mul_sum, Finset.sum_add_distrib]
  congr 3
  · split_ifs <;> simp [Finset.sum_ite_eq]
  · simp [Finset.sum_ite_eq]
  · simp [Finset.sum_ite_eq]

/-- The state `½ ∑_a |aa⟩`. -/
noncomputable def singletState (i : Fin 4 × Fin 4) : ℝ := if i.1 = i.2 then 1 / 2 else 0

theorem singletState_norm : singletState ⬝ᵥ singletState = 1 := by
  simp [dotProduct, singletState, Fintype.sum_prod_type]
  norm_num

/-- **The state `½ ∑ |aa⟩` is an eigenvector** with the eigenvalue `-3λ/(8π)`. -/
theorem channelMatrix_mulVec_singletState (lam : ℝ) :
    channelMatrix lam *ᵥ singletState = (-(3 * lam / (8 * π))) • singletState := by
  funext i
  have htr : ∑ c : Fin 4, singletState (c, c) = 2 := by
    simp [singletState]
    norm_num
  rw [channelMatrix_mulVec, htr, Pi.smul_apply, smul_eq_mul]
  have := pi_ne_zero
  by_cases h : i.1 = i.2
  · simp only [singletState, h, ite_true]
    ring
  · simp only [singletState, h, Ne.symm h, ite_false]
    ring

/-- The partial wave of the state `½ ∑ |aa⟩`. -/
theorem expectation_singletState (lam : ℝ) :
    singletState ⬝ᵥ channelMatrix lam *ᵥ singletState = -(3 * lam / (8 * π)) := by
  rw [channelMatrix_mulVec_singletState, dotProduct_smul, singletState_norm, smul_eq_mul,
    mul_one]

/-- **No channel is larger**: `|a₀| ≤ 3λ/(8π)` for every normalized state. -/
theorem abs_expectation_channelMatrix_le {lam : ℝ} (hlam : 0 ≤ lam) {x : Fin 4 × Fin 4 → ℝ}
    (hx : x ⬝ᵥ x = 1) : |x ⬝ᵥ channelMatrix lam *ᵥ x| ≤ 3 * lam / (8 * π) := by
  set T := ∑ c, x (c, c) with hT
  set S := ∑ i : Fin 4, ∑ j : Fin 4, x (i, j) ^ 2 with hS
  set A := ∑ i : Fin 4, ∑ j : Fin 4, x (i, j) * x (j, i) with hA
  have hS1 : S = 1 := by
    rw [← hx, dotProduct, Fintype.sum_prod_type, hS]
    simp only [sq]
  have hval : x ⬝ᵥ channelMatrix lam *ᵥ x = -(lam / (16 * π)) * (T ^ 2 + S + A) := by
    have h : ∀ i : Fin 4 × Fin 4, x i * (channelMatrix lam *ᵥ x) i
        = -(lam / (16 * π)) * ((if i.1 = i.2 then x i * T else 0) + x i ^ 2
          + x (i.1, i.2) * x (i.2, i.1)) := by
      intro i
      rw [channelMatrix_mulVec, ← hT]
      split_ifs <;> ring
    have e1 : ∑ i : Fin 4 × Fin 4, (if i.1 = i.2 then x i * T else 0) = T ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [← Finset.sum_mul, ← hT, sq]
    have e2 : ∑ i : Fin 4 × Fin 4, x i ^ 2 = S := by rw [Fintype.sum_prod_type]
    have e3 : ∑ i : Fin 4 × Fin 4, x (i.1, i.2) * x (i.2, i.1) = A := by
      rw [Fintype.sum_prod_type]
    rw [dotProduct, Finset.sum_congr rfl fun i _ => h i, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_add_distrib, e1, e2, e3]
  have hswap : ∑ i : Fin 4, ∑ j : Fin 4, x (j, i) ^ 2 = S := Finset.sum_comm
  have hplus : 0 ≤ S + A := by
    have h : ∑ i : Fin 4, ∑ j : Fin 4, (x (i, j) + x (j, i)) ^ 2 = 2 * (S + A) := by
      simp only [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hswap, ← hS, ← hA]
      ring
    have : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, (x (i, j) + x (j, i)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hminus : 0 ≤ S - A := by
    have h : ∑ i : Fin 4, ∑ j : Fin 4, (x (i, j) - x (j, i)) ^ 2 = 2 * (S - A) := by
      simp only [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      rw [hswap, ← hS, ← hA]
      ring
    have : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, (x (i, j) - x (j, i)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have htr : T ^ 2 ≤ 4 := by
    have h1 : T ^ 2 ≤ 4 * ∑ c, x (c, c) ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun c : Fin 4 => x (c, c))
      simpa using this
    have h2 : ∑ c, x (c, c) ^ 2 ≤ S :=
      Finset.sum_le_sum fun c _ => Finset.single_le_sum (f := fun j => x (c, j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
    linarith
  have h0 : 0 ≤ lam / (16 * π) := div_nonneg hlam (by positivity)
  have hb : 0 ≤ T ^ 2 + S + A := by nlinarith [sq_nonneg T]
  have hb' : T ^ 2 + S + A ≤ 6 := by linarith
  rw [hval, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg h0 hb),
    show 3 * lam / (8 * π) = lam / (16 * π) * 6 by ring]
  exact mul_le_mul_of_nonneg_left hb' h0

/-! ### The bounds -/

/-- With `m_H² = 2λv²` and `G = 1/(√2 v²)`: `3λ/(8π) = 3G m_H²/(8√2 π)`. -/
theorem singlet_eq_fermi {g v lam mH : ℝ} (hg : g ≠ 0) (hv : v ≠ 0)
    (hm : mH ^ 2 = 2 * lam * v ^ 2) :
    3 * lam / (8 * π) = 3 * fermiCouplingOfW g v * mH ^ 2 / (8 * √2 * π) := by
  have h2 : √2 ^ 2 = (2 : ℝ) := sq_sqrt zero_le_two
  have : (√2 : ℝ) ≠ 0 := (sqrt_pos.2 two_pos).ne'
  have := pi_ne_zero
  rw [fermiCouplingOfW_eq hg, hm]
  field_simp
  rw [h2]

/-- **The bound of Lee, Quigg and Thacker**: if the partial wave of lowest order in the channel
`½ ∑ |aa⟩` satisfies `|a₀| ≤ 1`, then `m_H² ≤ 8√2 π/(3G)`. -/
theorem higgs_mass_bound {g v lam mH a : ℝ} (hg : g ≠ 0) (hv : v ≠ 0)
    (hm : mH ^ 2 = 2 * lam * v ^ 2) (ha : a = singletState ⬝ᵥ channelMatrix lam *ᵥ singletState)
    (hu : |a| ≤ 1) : mH ^ 2 ≤ 8 * √2 * π / (3 * fermiCouplingOfW g v) := by
  have h2 : (0 : ℝ) < √2 := sqrt_pos.2 two_pos
  have hG : 0 < fermiCouplingOfW g v := by
    rw [fermiCouplingOfW_eq hg]
    exact div_pos one_pos (mul_pos h2 (pow_two_pos_of_ne_zero hv))
  rw [ha, expectation_singletState, abs_neg] at hu
  have h1 := (le_abs_self _).trans hu
  rw [singlet_eq_fermi hg hv hm, div_le_one (by positivity)] at h1
  rw [le_div_iff₀ (mul_pos (by norm_num) hG)]
  linear_combination h1

/-- **The bound from a unitary `S` matrix**: let `1 + 2ia` be unitary on the states of two bosons,
and let the value of lowest order be the real part of `a` in the channel `½ ∑ |aa⟩`. Then
`m_H² ≤ 4√2 π/(3G)`. -/
theorem higgs_mass_bound_of_unitary {g v lam mH : ℝ} (hg : g ≠ 0) (hv : v ≠ 0)
    (hm : mH ^ 2 = 2 * lam * v ^ 2) {a : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ}
    (hS : 1 + (2 * I) • a ∈ unitaryGroup (Fin 4 × Fin 4) ℂ)
    (hre : (star (fun i => (singletState i : ℂ)) ⬝ᵥ a *ᵥ fun i => (singletState i : ℂ)).re
      = singletState ⬝ᵥ channelMatrix lam *ᵥ singletState) :
    mH ^ 2 ≤ 4 * √2 * π / (3 * fermiCouplingOfW g v) := by
  have h2 : (0 : ℝ) < √2 := sqrt_pos.2 two_pos
  have hG : 0 < fermiCouplingOfW g v := by
    rw [fermiCouplingOfW_eq hg]
    exact div_pos one_pos (mul_pos h2 (pow_two_pos_of_ne_zero hv))
  have hx : star (fun i => (singletState i : ℂ)) ⬝ᵥ (fun i => (singletState i : ℂ)) = 1 := by
    have h : star (fun i => (singletState i : ℂ)) ⬝ᵥ (fun i => (singletState i : ℂ))
        = ((singletState ⬝ᵥ singletState : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, conj_ofReal, ofReal_sum, ofReal_mul]
    rw [h, singletState_norm, ofReal_one]
  have h1 := Mathematics.abs_re_le_half_of_norm_one_add_le
    (Mathematics.norm_one_add_expectation_le_one hS hx)
  rw [hre, expectation_singletState, abs_neg] at h1
  have h3 := (le_abs_self _).trans h1
  rw [singlet_eq_fermi hg hv hm, div_le_iff₀ (by positivity)] at h3
  rw [le_div_iff₀ (mul_pos (by norm_num) hG)]
  linear_combination h3

end PhysicsMath.ParticlePhysics.WeakBosons
