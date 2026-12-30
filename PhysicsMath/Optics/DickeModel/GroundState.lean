module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PhysicsMath.CondensedMatter.ElectronPhonon.NumberStates
public import PhysicsMath.Mathematics.CollectiveSpin

/-!
# The Dicke model: many atoms and one mode of light

`N` atoms with two levels and one mode of light (`ħ = 1`):

`H = ω a†a + ω₀ J_z + (λ/√N) (a + a†) 2J_x`,

with `J` the sum of the spins of the atoms. The states are the families `ψ s` of states of the mode
(with amplitudes that decrease fast with the number of photons), indexed by the words `s` of the
`N` spins; all of them, not only the symmetric ones. For a normalized state the energy is
`⟨ψ, Hψ⟩`, and `E_N` is its infimum.

Completing the square in `a` and using `J_x² ≤ (N/2)(N/2 + 1) - J_z²` gives a lower bound, a
product of a coherent state of the mode and spins that all point in one direction an upper bound:

`N e(λ) - 2λ²/ω ≤ E_N ≤ N e(λ)`,

`e(λ) = min_{|c| ≤ 1} (ω₀c/2 - (λ²/ω)(1 - c²))`.

So `E_N/N → e(λ)`. With `λ_c = √(ωω₀)/2`, `e = -ω₀/2` for `λ ≤ λ_c` and
`e = -(λ²/ω)(1 + λ_c⁴/λ⁴)` for `λ > λ_c`: **a quantum phase transition** (Hepp and Lieb). `e` and
its first derivative are continuous, the second derivative jumps from `0` to `-8/ω`.

## Physical assumptions
- Inputs: the Hamiltonian above, for atoms with two levels that all couple with the same strength
  to one mode. The term quadratic in the vector potential is absent here; see `PhotonNumber.lean`.

## Not covered
Positive temperatures (Wang and Hioe), the excitation spectrum, the parity symmetry and its
breaking, the convergence of the fluctuations.

## Main definitions
- `DickeStates`, `dickeHamiltonian`, `dickeEnergy`, `dickeGroundEnergy`, `dickePerAtom`

## Main results
- `inner_dickeHamiltonian`
- `isLeast_dickePerAtom`
- `le_dickeEnergy`, `exists_dickeEnergy_eq`: the two bounds
- `dickeGroundEnergy_bounds`, `tendsto_dickeGroundEnergy_div`
- `hasDerivAt_dickeDensity`, `hasDerivWithinAt_dickeSlope_left`,
  `hasDerivWithinAt_dickeSlope_right`: the order of the transition

## References
- R. H. Dicke, *Coherence in Spontaneous Radiation Processes*, Phys. Rev. **93**, 99 (1954)
- K. Hepp, E. H. Lieb, *On the superradiant phase transition for molecules in a quantized
  radiation field: the Dicke maser model*, Ann. Phys. **76**, 360 (1973)
- K. Hepp, E. H. Lieb, *Equilibrium Statistical Mechanics of Matter Interacting with the
  Quantized Radiation Field*, Phys. Rev. A **8**, 2517 (1973)
- Y. K. Wang, F. T. Hioe, *Phase Transition in the Dicke Model of Superradiance*, Phys. Rev. A
  **7**, 831 (1973) (not covered)
-/

@[expose] public section

open Set Filter Matrix
open scoped InnerProductSpace ComplexConjugate Topology

namespace PhysicsMath.Optics.DickeModel

open Mathematics CondensedMatter.ElectronPhonon

/-- The states of `N` two-level atoms and one mode of light. -/
abbrev DickeStates (N : ℕ) := SpinWords (Fin N) (rapidStates Unit)

variable {N : ℕ} {ω ω₀ l g : ℝ}

/-- The annihilation operator of the photons. -/
noncomputable def lower : DickeStates N →ₗ[ℂ] DickeStates N where
  toFun ψ := WithLp.toLp 2 fun s => lowerState () (ψ s)
  map_add' ψ φ := by
    refine PiLp.ext fun s => ?_
    exact map_add (lowerState ()) (ψ s) (φ s)
  map_smul' c ψ := by
    refine PiLp.ext fun s => ?_
    exact map_smul (lowerState ()) c (ψ s)

/-- The creation operator of the photons. -/
noncomputable def raise : DickeStates N →ₗ[ℂ] DickeStates N where
  toFun ψ := WithLp.toLp 2 fun s => raiseState () (ψ s)
  map_add' ψ φ := by
    refine PiLp.ext fun s => ?_
    exact map_add (raiseState ()) (ψ s) (φ s)
  map_smul' c ψ := by
    refine PiLp.ext fun s => ?_
    exact map_smul (raiseState ()) c (ψ s)

@[simp] theorem lower_apply (ψ : DickeStates N) (s) : lower ψ s = lowerState () (ψ s) := rfl

@[simp] theorem raise_apply (ψ : DickeStates N) (s) : raise ψ s = raiseState () (ψ s) := rfl

/-- Scalars in the second argument of the scalar product of `DickeStates`. -/
theorem inner_smul_states (c : ℂ) (φ ψ : DickeStates N) : ⟪φ, c • ψ⟫_ℂ = c * ⟪φ, ψ⟫_ℂ :=
  inner_smul_right φ ψ c

/-- The norm of a multiple of a state. -/
theorem norm_smul_states (c : ℂ) (ψ : DickeStates N) : ‖c • ψ‖ = ‖c‖ * ‖ψ‖ :=
  norm_smul c ψ

theorem inner_raise (φ ψ : DickeStates N) : ⟪raise φ, ψ⟫_ℂ = ⟪φ, lower ψ⟫_ℂ := by
  simp only [PiLp.inner_apply, raise_apply, lower_apply]
  exact Finset.sum_congr rfl fun s _ => (numberModes Unit).inner_adag () (φ s) (ψ s)

theorem inner_lower (φ ψ : DickeStates N) : ⟪lower φ, ψ⟫_ℂ = ⟪φ, raise ψ⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_raise, inner_conj_symm]

/-- The spins and the mode are independent. -/
theorem lower_totalSpin (k : Fin 3) (ψ : DickeStates N) :
    lower (totalSpinAt k ψ) = totalSpinAt k (lower ψ) := by
  refine PiLp.ext fun s => ?_
  simp only [lower_apply, totalSpinAt, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    spinAt_apply, map_sum, map_smul]

/-- **The Dicke Hamiltonian** `ω a†a + ω₀ J_z + (λ/√N)(a + a†) 2J_x`. -/
noncomputable def dickeHamiltonian (N : ℕ) (ω ω₀ l : ℝ) : DickeStates N →ₗ[ℂ] DickeStates N :=
  (ω : ℂ) • (raise ∘ₗ lower) + (ω₀ : ℂ) • totalSpinAt 2
    + ((l / √N : ℝ) : ℂ) • ((lower + raise) ∘ₗ ((2 : ℂ) • totalSpinAt 0))

/-- The energy `ω‖aψ‖² + ω₀⟨J_z⟩ + (4λ/√N) Re⟨J_x ψ, aψ⟩`. -/
noncomputable def dickeEnergy (ω ω₀ l : ℝ) (ψ : DickeStates N) : ℝ :=
  ω * ‖lower ψ‖ ^ 2 + ω₀ * (⟪ψ, totalSpinAt 2 ψ⟫_ℂ).re
    + 4 * l / √N * (⟪totalSpinAt 0 ψ, lower ψ⟫_ℂ).re

/-- `⟨ψ, Hψ⟩` is the energy. -/
theorem inner_dickeHamiltonian (ψ : DickeStates N) :
    (⟪ψ, dickeHamiltonian N ω ω₀ l ψ⟫_ℂ).re = dickeEnergy ω ω₀ l ψ := by
  have h1 : (⟪ψ, raise (lower ψ)⟫_ℂ).re = ‖lower ψ‖ ^ 2 := by
    rw [← inner_lower]
    exact (@norm_sq_eq_re_inner ℂ _ _ _ _ (lower ψ)).symm
  have h2 : ⟪ψ, lower (totalSpinAt 0 ψ)⟫_ℂ = ⟪totalSpinAt 0 ψ, lower ψ⟫_ℂ := by
    rw [lower_totalSpin, ← inner_totalSpinAt]
  have h3 : ⟪ψ, raise (totalSpinAt 0 ψ)⟫_ℂ = ⟪lower ψ, totalSpinAt 0 ψ⟫_ℂ :=
    (inner_lower _ _).symm
  have h4 : (⟪ψ, raise (totalSpinAt 0 ψ)⟫_ℂ).re = (⟪totalSpinAt 0 ψ, lower ψ⟫_ℂ).re := by
    rw [h3, ← inner_conj_symm, Complex.conj_re]
  simp only [dickeHamiltonian, dickeEnergy, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, map_smul, inner_add_right, inner_smul_states, Complex.add_re,
    Complex.re_ofReal_mul]
  rw [h1, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
  simp only [Complex.re_ofReal_mul]
  rw [h2, Complex.add_re, h4]
  ring

/-! ### The energy per atom -/

/-- The energy per atom as a function of `g = λ²/ω`. -/
noncomputable def dickePerAtom (ω₀ g : ℝ) : ℝ :=
  if g ≤ ω₀ / 4 then -(ω₀ / 2) else -(g + ω₀ ^ 2 / (16 * g))

/-- The value of `c = 2J_z/N` at which the minimum is taken. -/
noncomputable def dickeAngle (ω₀ g : ℝ) : ℝ :=
  if g ≤ ω₀ / 4 then -1 else -(ω₀ / (4 * g))

theorem abs_dickeAngle_le (h₀ : 0 ≤ ω₀) : |dickeAngle ω₀ g| ≤ 1 := by
  unfold dickeAngle
  split_ifs with h
  · simp
  · have hg : 0 < g := lt_of_le_of_lt (by positivity) (not_le.1 h)
    rw [abs_neg, abs_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith [not_le.1 h]

theorem dickePerAtom_eq_angle (h₀ : 0 ≤ ω₀) :
    ω₀ * dickeAngle ω₀ g / 2 - g * (1 - dickeAngle ω₀ g ^ 2) = dickePerAtom ω₀ g := by
  unfold dickeAngle dickePerAtom
  split_ifs with h
  · ring
  · have hg : 0 < g := lt_of_le_of_lt (by positivity) (not_le.1 h)
    have := hg.ne'
    field_simp
    ring

/-- `e = min_{|c| ≤ 1} (ω₀c/2 - g(1 - c²))`. -/
theorem isLeast_dickePerAtom (h₀ : 0 ≤ ω₀) (hg : 0 ≤ g) :
    IsLeast ((fun c => ω₀ * c / 2 - g * (1 - c ^ 2)) '' Icc (-1) 1) (dickePerAtom ω₀ g) := by
  refine ⟨⟨dickeAngle ω₀ g, abs_le.1 (abs_dickeAngle_le h₀), dickePerAtom_eq_angle h₀⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  unfold dickePerAtom
  split_ifs with h
  · have h1 : 0 ≤ (c + 1) * (ω₀ / 2 - g * (1 - c)) := by
      refine mul_nonneg (by linarith [hc.1]) ?_
      have := mul_le_mul_of_nonneg_left (show 1 - c ≤ 2 by linarith [hc.1]) hg
      linarith
    linear_combination h1
  · have hg' : 0 < g := lt_of_le_of_lt (by positivity) (not_le.1 h)
    have e : ω₀ * c / 2 - g * (1 - c ^ 2) - -(g + ω₀ ^ 2 / (16 * g))
        = g * (c + ω₀ / (4 * g)) ^ 2 := by
      have := hg'.ne'
      field_simp
      ring
    have : 0 ≤ g * (c + ω₀ / (4 * g)) ^ 2 := by positivity
    linarith

/-! ### The two bounds -/

private theorem casimir_x_z (ψ : DickeStates N) :
    ‖totalSpinAt 0 ψ‖ ^ 2
      ≤ (N / 2) * (N / 2 + 1) * ‖ψ‖ ^ 2 - ‖totalSpinAt 2 ψ‖ ^ 2 := by
  have h := sum_norm_sq_totalSpinAt_le ψ
  rw [Fin.sum_univ_three, Fintype.card_fin] at h
  have := sq_nonneg ‖totalSpinAt 1 ψ‖
  linarith

private theorem norm_sq_totalSpin_two (ψ : DickeStates N) :
    ‖totalSpinAt 2 ψ‖ ^ 2 = ∑ s, wordSpin s ^ 2 * ‖ψ s‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [totalSpinAt_two, norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]

private theorem inner_totalSpin_two (ψ : DickeStates N) :
    (⟪ψ, totalSpinAt 2 ψ⟫_ℂ).re = ∑ s, wordSpin s * ‖ψ s‖ ^ 2 := by
  rw [PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [totalSpinAt_two, inner_smul_right, Complex.re_ofReal_mul]
  exact congrArg _ (@norm_sq_eq_re_inner ℂ _ _ _ _ (ψ s)).symm

/-- **Completing the square** for any field `X` in the place of `a + a†`, with the energy
`w‖X‖²/4 + ω₀⟨J_z⟩ + (2λ/√N) Re⟨J_x ψ, X⟩`. -/
theorem le_dickeEnergy_of_field {w : ℝ} (hw : 0 < w) (h₀ : 0 ≤ ω₀) (hN : N ≠ 0)
    (ψ X : DickeStates N) :
    (N * dickePerAtom ω₀ (l ^ 2 / w) - 2 * (l ^ 2 / w)) * ‖ψ‖ ^ 2
      ≤ w / 4 * ‖X‖ ^ 2 + ω₀ * (⟪ψ, totalSpinAt 2 ψ⟫_ℂ).re
        + 2 * l / √N * (⟪totalSpinAt 0 ψ, X⟫_ℂ).re := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  set g := l ^ 2 / w with hg
  have hg0 : 0 ≤ g := by positivity
  set t := 4 * l / (w * √N) with ht
  -- the square
  have square : 0 ≤ w / 4 * ‖X + (t : ℂ) • totalSpinAt 0 ψ‖ ^ 2 := by positivity
  have expand : w / 4 * ‖X + (t : ℂ) • totalSpinAt 0 ψ‖ ^ 2
      = w / 4 * ‖X‖ ^ 2 + 2 * l / √N * (⟪totalSpinAt 0 ψ, X⟫_ℂ).re
        + 4 * g / N * ‖totalSpinAt 0 ψ‖ ^ 2 := by
    rw [@norm_add_sq ℂ, norm_smul_states, inner_smul_states, Complex.norm_real, mul_pow,
      Real.norm_eq_abs, sq_abs]
    have e : (RCLike.re ((t : ℂ) * ⟪X, totalSpinAt 0 ψ⟫_ℂ) : ℝ)
        = t * (⟪totalSpinAt 0 ψ, X⟫_ℂ).re := by
      rw [← inner_conj_symm]
      change ((t : ℂ) * conj _).re = _
      rw [Complex.re_ofReal_mul, Complex.conj_re]
    rw [e]
    have hs : √(N : ℝ) ^ 2 = N := Real.sq_sqrt hN0.le
    have hs0 : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.2 hN0).ne'
    have t2 : w / 4 * t ^ 2 = 4 * g / N := by
      rw [ht, hg, div_pow, mul_pow w, hs]
      field_simp
    have t1 : w / 4 * (2 * t) = 2 * l / √N := by
      rw [ht]
      field_simp
    linear_combination (⟪totalSpinAt 0 ψ, X⟫_ℂ).re * t1 + ‖totalSpinAt 0 ψ‖ ^ 2 * t2
  -- the spins
  have spins : (N * dickePerAtom ω₀ g - 2 * g) * ‖ψ‖ ^ 2
      ≤ ω₀ * (⟪ψ, totalSpinAt 2 ψ⟫_ℂ).re
        - 4 * g / N * ((N / 2) * (N / 2 + 1) * ‖ψ‖ ^ 2 - ‖totalSpinAt 2 ψ‖ ^ 2) := by
    rw [inner_totalSpin_two, norm_sq_totalSpin_two, PiLp.norm_sq_eq_of_L2]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    set m := wordSpin s with hm
    set c := 2 * m / N with hc
    have hcm : m = N * c / 2 := by
      rw [hc]
      field_simp
    have hc1 : c ∈ Icc (-1 : ℝ) 1 := by
      have h := abs_wordSpin_le s
      rw [Fintype.card_fin, ← hm] at h
      obtain ⟨h1, h2⟩ := abs_le.1 h
      constructor
      · rw [hc, le_div_iff₀ hN0]
        linarith
      · rw [hc, div_le_one hN0]
        linarith
    have hmin := (isLeast_dickePerAtom h₀ hg0).2 ⟨c, hc1, rfl⟩
    have e : ω₀ * (m * ‖ψ s‖ ^ 2) - 4 * g / N * (N / 2 * (N / 2 + 1) * ‖ψ s‖ ^ 2
        - m ^ 2 * ‖ψ s‖ ^ 2)
        = (N * (ω₀ * c / 2 - g * (1 - c ^ 2)) - 2 * g) * ‖ψ s‖ ^ 2 := by
      rw [hcm]
      field_simp
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hmin hN0.le) _) (sq_nonneg _)
  have cas := mul_le_mul_of_nonneg_left (casimir_x_z ψ) (show 0 ≤ 4 * g / N by positivity)
  linarith

/-- **The lower bound**. -/
theorem le_dickeEnergy (hω : 0 < ω) (h₀ : 0 ≤ ω₀) (hN : N ≠ 0) (ψ : DickeStates N) :
    (N * dickePerAtom ω₀ (l ^ 2 / ω) - 2 * (l ^ 2 / ω)) * ‖ψ‖ ^ 2 ≤ dickeEnergy ω ω₀ l ψ := by
  have h := le_dickeEnergy_of_field (l := l) hω h₀ hN ψ ((2 : ℂ) • lower ψ)
  rw [norm_smul_states, inner_smul_states, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.re_ofReal_mul, Complex.norm_real, Real.norm_of_nonneg zero_le_two] at h
  have e : ω / 4 * (2 * ‖lower ψ‖) ^ 2 = ω * ‖lower ψ‖ ^ 2 := by ring
  have e2 : 2 * l / √N * (2 * (⟪totalSpinAt 0 ψ, lower ψ⟫_ℂ).re)
      = 4 * l / √N * (⟪totalSpinAt 0 ψ, lower ψ⟫_ℂ).re := by ring
  rw [e, e2] at h
  exact h

/-- **The upper bound**: a coherent state of the mode and all spins in one direction have the
energy `N e`. -/
theorem exists_dickeEnergy_eq (hω : 0 < ω) (h₀ : 0 ≤ ω₀) (hN : N ≠ 0) :
    ∃ ψ : DickeStates N, ‖ψ‖ = 1 ∧ dickeEnergy ω ω₀ l ψ = N * dickePerAtom ω₀ (l ^ 2 / ω) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  set g := l ^ 2 / ω with hg
  set c := dickeAngle ω₀ g with hc
  obtain ⟨hc1, hc2⟩ := abs_le.1 (abs_dickeAngle_le (g := g) h₀)
  rw [← hc] at hc1 hc2
  set p := √((1 + c) / 2) with hp
  set q := √((1 - c) / 2) with hq
  have hp2 : p ^ 2 = (1 + c) / 2 := Real.sq_sqrt (by linarith)
  have hq2 : q ^ 2 = (1 - c) / 2 := Real.sq_sqrt (by linarith)
  set u : Fin 2 → ℂ := ![(p : ℂ), (q : ℂ)] with hu
  have hu1 : ∑ x, conj (u x) * u x = 1 := by
    have h : p * p + q * q = 1 := by
      rw [← sq, ← sq, hp2, hq2]
      ring
    simp only [hu, Fin.sum_univ_two, cons_val_zero, cons_val_one,
      Complex.conj_ofReal]
    exact_mod_cast h
  set α := -(2 * l * √N * (p * q)) / ω with hα
  set v := coherentVector fun _ : Unit => (α : ℂ) with hv
  set ψ : DickeStates N := productState u v with hψ
  have hv1 : ⟪v, v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hv, norm_coherentVector]
    simp
  have hnorm : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [hψ, inner_productState u hu1, hv1]
  have hψ1 : ‖ψ‖ = 1 := by
    have h : ‖ψ‖ ^ 2 = 1 := by
      rw [@norm_sq_eq_re_inner ℂ, hnorm, RCLike.one_re]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  have hlow : lower ψ = (α : ℂ) • ψ := by
    refine PiLp.ext fun s => ?_
    have h : lowerState () v = (α : ℂ) • v := isCoherent_coherentVector (fun _ => (α : ℂ)) ()
    change lowerState () ((∏ i, u (s i)) • v) = (α : ℂ) • (∏ i, u (s i)) • v
    rw [map_smul, h, smul_comm]
  have mean : ∀ k : Fin 3, ⟪ψ, totalSpinAt k ψ⟫_ℂ
      = N * ∑ x, ∑ y, conj (u x) * pauliSigma k x y / 2 * u y := by
    intro k
    simp only [totalSpinAt, LinearMap.sum_apply, inner_sum, hψ, inner_spinAt_product u hu1, hv1,
      mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have mz : (⟪ψ, totalSpinAt 2 ψ⟫_ℂ).re = N * (c / 2) := by
    have e : ∑ x, ∑ y, conj (u x) * pauliSigma 2 x y / 2 * u y
        = ((p ^ 2 / 2 - q ^ 2 / 2 : ℝ) : ℂ) := by
      simp [hu, pauliSigma, Fin.sum_univ_two]
      ring
    have e2 : p ^ 2 / 2 - q ^ 2 / 2 = c / 2 := by
      rw [hp2, hq2]
      ring
    rw [mean, e, e2, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  have mx : (⟪ψ, totalSpinAt 0 ψ⟫_ℂ).re = N * (p * q) := by
    have e : ∑ x, ∑ y, conj (u x) * pauliSigma 0 x y / 2 * u y = ((p * q : ℝ) : ℂ) := by
      simp [hu, pauliSigma, Fin.sum_univ_two]
      ring
    rw [mean, e, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  have cross : (⟪totalSpinAt 0 ψ, lower ψ⟫_ℂ).re = α * (N * (p * q)) := by
    rw [hlow, inner_smul_states, inner_totalSpinAt, Complex.re_ofReal_mul, mx]
  have nl : ‖lower ψ‖ ^ 2 = α ^ 2 := by
    rw [hlow, norm_smul_states, hψ1, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨ψ, hψ1, ?_⟩
  have hs : √(N : ℝ) ^ 2 = N := Real.sq_sqrt hN0.le
  have hs0 : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.2 hN0).ne'
  have hpq : (p * q) ^ 2 = (1 - c ^ 2) / 4 := by
    rw [mul_pow, hp2, hq2]
    ring
  have e1 : ω * α ^ 2 = 4 * g * N * (p * q) ^ 2 := by
    have e : α ^ 2 = 4 * l ^ 2 * √N ^ 2 * (p * q) ^ 2 / ω ^ 2 := by
      rw [hα]
      ring
    rw [e, hs, hg]
    field_simp
  have e2 : 4 * l / √N * (α * (N * (p * q))) = -(8 * g * N * (p * q) ^ 2) := by
    have e : α = -(2 * l * √N * (p * q)) / ω := hα
    rw [e, hg]
    field_simp
    ring
  rw [dickeEnergy, nl, mz, cross, e1, e2, ← dickePerAtom_eq_angle h₀, ← hc]
  linear_combination (-(4 * g * N)) * hpq

/-- The state without photons with all spins down. -/
theorem exists_vacuum_down (N : ℕ) : ∃ ψ : DickeStates N, ‖ψ‖ = 1 ∧ lower ψ = 0 ∧
    totalSpinAt 2 ψ = ((-(N / 2) : ℝ) : ℂ) • ψ := by
  set u : Fin 2 → ℂ := ![0, 1] with hu
  set v := coherentVector fun _ : Unit => (0 : ℂ) with hv
  set ψ : DickeStates N := productState u v with hψ
  have hu1 : ∑ x, conj (u x) * u x = 1 := by
    simp [hu, Fin.sum_univ_two]
  have hnorm : ‖ψ‖ = 1 := by
    have hv1 : ⟪v, v⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hv, norm_coherentVector]
      simp
    have h : ‖ψ‖ ^ 2 = 1 := by
      rw [@norm_sq_eq_re_inner ℂ, hψ, inner_productState u hu1, hv1, RCLike.one_re]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  refine ⟨ψ, hnorm, ?_, ?_⟩
  · refine PiLp.ext fun s => ?_
    have h : lowerState () v = (0 : ℂ) • v := isCoherent_coherentVector (fun _ => (0 : ℂ)) ()
    change lowerState () ((∏ i, u (s i)) • v) = 0
    rw [map_smul, h, zero_smul, smul_zero]
  · refine PiLp.ext fun s => ?_
    rw [totalSpinAt_two]
    change (wordSpin s : ℂ) • ψ s = ((-(N / 2) : ℝ) : ℂ) • ψ s
    by_cases h : ∀ i, s i = 1
    · have e : wordSpin s = -(N / 2) := by
        simp [wordSpin, h]
        ring
      rw [e]
    · obtain ⟨i, hi⟩ := not_forall.1 h
      have h0 : s i = 0 := (Fin.exists_fin_two.1 ⟨s i, rfl⟩).elim id fun h => absurd h hi
      have z : ψ s = 0 := by
        change (∏ i, u (s i)) • v = 0
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0]; rfl), zero_smul]
      rw [z, smul_zero, smul_zero]

/-! ### The ground state energy -/

/-- The energies of the normalized states. -/
noncomputable def dickeEnergies (N : ℕ) (ω ω₀ l : ℝ) : Set ℝ :=
  (fun ψ : DickeStates N => dickeEnergy ω ω₀ l ψ) '' {ψ | ‖ψ‖ = 1}

/-- `E_N`, the infimum of the energy of the normalized states. -/
noncomputable def dickeGroundEnergy (N : ℕ) (ω ω₀ l : ℝ) : ℝ :=
  sInf (dickeEnergies N ω ω₀ l)

/-- `N e(λ) - 2λ²/ω ≤ E_N ≤ N e(λ)`. -/
theorem dickeGroundEnergy_bounds (hω : 0 < ω) (h₀ : 0 ≤ ω₀) (hN : N ≠ 0) :
    N * dickePerAtom ω₀ (l ^ 2 / ω) - 2 * (l ^ 2 / ω) ≤ dickeGroundEnergy N ω ω₀ l ∧
      dickeGroundEnergy N ω ω₀ l ≤ N * dickePerAtom ω₀ (l ^ 2 / ω) := by
  have low : N * dickePerAtom ω₀ (l ^ 2 / ω) - 2 * (l ^ 2 / ω)
      ∈ lowerBounds (dickeEnergies N ω ω₀ l) := by
    rintro _ ⟨ψ, hψ, rfl⟩
    have h := le_dickeEnergy (l := l) hω h₀ hN ψ
    rwa [show ‖ψ‖ = 1 from hψ, one_pow, mul_one] at h
  obtain ⟨ψ, hψ, he⟩ := exists_dickeEnergy_eq (l := l) hω h₀ hN
  have mem : N * dickePerAtom ω₀ (l ^ 2 / ω) ∈ dickeEnergies N ω ω₀ l := ⟨ψ, hψ, he⟩
  exact ⟨le_csInf ⟨_, mem⟩ low, csInf_le ⟨_, low⟩ mem⟩

/-- **`E_N/N → e(λ)`**. -/
theorem tendsto_dickeGroundEnergy_div (hω : 0 < ω) (h₀ : 0 ≤ ω₀) :
    Tendsto (fun N : ℕ => dickeGroundEnergy N ω ω₀ l / N) atTop
      (𝓝 (dickePerAtom ω₀ (l ^ 2 / ω))) := by
  set e := dickePerAtom ω₀ (l ^ 2 / ω) with he
  have low : Tendsto (fun N : ℕ => e - 2 * (l ^ 2 / ω) / N) atTop (𝓝 e) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 * (l ^ 2 / ω))).const_sub e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [eventually_ne_atTop 0] with N hN
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
    have h := dickeGroundEnergy_bounds (l := l) hω h₀ hN
    rw [← he] at h
  · rw [le_div_iff₀ hN0, sub_mul, div_mul_cancel₀ _ hN0.ne']
    linarith [h.1]
  · rw [div_le_iff₀ hN0]
    linarith [h.2]

/-! ### The transition -/

/-- The derivative of `e` with respect to `g = λ²/ω`. -/
noncomputable def dickePerAtomSlope (ω₀ g : ℝ) : ℝ :=
  if g ≤ ω₀ / 4 then 0 else -1 + ω₀ ^ 2 / (16 * g ^ 2)

theorem hasDerivAt_dickePerAtom (h₀ : 0 < ω₀) (g : ℝ) :
    HasDerivAt (dickePerAtom ω₀) (dickePerAtomSlope ω₀ g) g := by
  have branch : ∀ x, 0 < x → HasDerivAt (fun g => -(g + ω₀ ^ 2 / (16 * g)))
      (-1 + ω₀ ^ 2 / (16 * x ^ 2)) x := by
    intro x hx
    have h := ((hasDerivAt_id x).add ((hasDerivAt_const x (ω₀ ^ 2)).div
      ((hasDerivAt_id x).const_mul 16) (mul_ne_zero (by norm_num) hx.ne'))).neg
    refine h.congr_deriv ?_
    have := hx.ne'
    simp only [id_eq]
    field_simp
    ring
  have hc : 0 < ω₀ / 4 := by positivity
  rcases lt_trichotomy g (ω₀ / 4) with h | h | h
  · rw [dickePerAtomSlope, ite_eq_left h.le]
    refine (hasDerivAt_const g (-(ω₀ / 2))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx
    exact ite_eq_left (le_of_lt hx)
  · subst h
    rw [dickePerAtomSlope, ite_eq_left le_rfl]
    have left : HasDerivWithinAt (dickePerAtom ω₀) 0 (Iic (ω₀ / 4)) (ω₀ / 4) :=
      (hasDerivWithinAt_const _ _ (-(ω₀ / 2))).congr (fun x hx => ite_eq_left hx)
        (ite_eq_left le_rfl)
    have val : -(ω₀ / 4 + ω₀ ^ 2 / (16 * (ω₀ / 4))) = -(ω₀ / 2) := by
      have := h₀.ne'
      field_simp
      ring
    have right : HasDerivWithinAt (dickePerAtom ω₀) 0 (Ici (ω₀ / 4)) (ω₀ / 4) := by
      have e : -1 + ω₀ ^ 2 / (16 * (ω₀ / 4) ^ 2) = 0 := by
        have := h₀.ne'
        field_simp
        ring
      have h := (branch _ hc).hasDerivWithinAt (s := Ici (ω₀ / 4))
      rw [e] at h
      refine h.congr (fun x hx => ?_) ?_
      · rcases eq_or_lt_of_le (show ω₀ / 4 ≤ x from hx) with rfl | hx'
        · rw [dickePerAtom, ite_eq_left le_rfl, val]
        · exact ite_eq_right (not_le.2 hx')
      · rw [dickePerAtom, ite_eq_left le_rfl, val]
    have := left.union right
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [dickePerAtomSlope, ite_eq_right (not_le.2 h)]
    refine (branch g (hc.trans h)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact ite_eq_right (not_le.2 hx)

/-- The critical coupling `λ_c = √(ωω₀)/2`. -/
noncomputable def criticalCoupling (ω ω₀ : ℝ) : ℝ :=
  √(ω * ω₀) / 2

/-- The energy per atom as a function of the coupling `λ`. -/
noncomputable def dickeDensity (ω ω₀ l : ℝ) : ℝ :=
  dickePerAtom ω₀ (l ^ 2 / ω)

/-- The derivative of `dickeDensity` with respect to `λ`. -/
noncomputable def dickeSlope (ω ω₀ l : ℝ) : ℝ :=
  dickePerAtomSlope ω₀ (l ^ 2 / ω) * (2 * l / ω)

theorem hasDerivAt_dickeDensity (h₀ : 0 < ω₀) (l : ℝ) :
    HasDerivAt (dickeDensity ω ω₀) (dickeSlope ω ω₀ l) l := by
  have h : HasDerivAt (fun l : ℝ => l ^ 2 / ω) (2 * l / ω) l := by
    simpa using (hasDerivAt_pow 2 l).div_const ω
  exact (hasDerivAt_dickePerAtom h₀ _).comp l h

private theorem criticalCoupling_sq (hω : 0 < ω) (h₀ : 0 < ω₀) :
    criticalCoupling ω ω₀ ^ 2 = ω * ω₀ / 4 := by
  rw [criticalCoupling, div_pow, Real.sq_sqrt (mul_pos hω h₀).le]
  norm_num

private theorem criticalCoupling_pos (hω : 0 < ω) (h₀ : 0 < ω₀) : 0 < criticalCoupling ω ω₀ :=
  div_pos (Real.sqrt_pos.2 (mul_pos hω h₀)) two_pos

private theorem sq_div_le_iff (hω : 0 < ω) (h₀ : 0 < ω₀) {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / ω ≤ ω₀ / 4 ↔ x ≤ criticalCoupling ω ω₀ := by
  rw [← pow_le_pow_iff_left₀ hx (criticalCoupling_pos hω h₀).le two_ne_zero,
    criticalCoupling_sq hω h₀, div_le_iff₀ hω]
  constructor <;> intro h <;> linarith

/-- Below the critical coupling the second derivative is `0`. -/
theorem hasDerivWithinAt_dickeSlope_left (hω : 0 < ω) (h₀ : 0 < ω₀) :
    HasDerivWithinAt (dickeSlope ω ω₀) 0 (Iic (criticalCoupling ω ω₀))
      (criticalCoupling ω ω₀) := by
  have hc := criticalCoupling_pos hω h₀
  have zero : ∀ x, 0 ≤ x → x ≤ criticalCoupling ω ω₀ → dickeSlope ω ω₀ x = 0 := by
    intro x hx hxc
    rw [dickeSlope, dickePerAtomSlope, ite_eq_left ((sq_div_le_iff hω h₀ hx).2 hxc), zero_mul]
  refine (hasDerivWithinAt_const (criticalCoupling ω ω₀) (Iic (criticalCoupling ω ω₀))
    (0 : ℝ)).congr_of_eventuallyEq ?_ (zero _ hc.le le_rfl)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hc)]
    with x h1 h2
  exact zero x (le_of_lt h2) h1

/-- **Above the critical coupling the second derivative starts at `-8/ω`**: it jumps. -/
theorem hasDerivWithinAt_dickeSlope_right (hω : 0 < ω) (h₀ : 0 < ω₀) :
    HasDerivWithinAt (dickeSlope ω ω₀) (-(8 / ω)) (Ici (criticalCoupling ω ω₀))
      (criticalCoupling ω ω₀) := by
  set a := criticalCoupling ω ω₀ with ha
  have hc : 0 < a := criticalCoupling_pos hω h₀
  have ha2 : a ^ 2 = ω * ω₀ / 4 := criticalCoupling_sq hω h₀
  set F : ℝ → ℝ := fun x => -(2 * x / ω) + ω₀ ^ 2 * ω / (8 * x ^ 3) with hF
  have formula : ∀ x, a < x → dickeSlope ω ω₀ x = F x := by
    intro x hx
    have hx0 : 0 < x := hc.trans hx
    rw [dickeSlope, dickePerAtomSlope,
      ite_eq_right fun h => hx.not_ge ((sq_div_le_iff hω h₀ hx0.le).1 h), hF]
    have := hx0.ne'
    have := hω.ne'
    field_simp
    ring
  have value : F a = 0 := by
    have e : F a = (ω₀ ^ 2 * ω ^ 2 - 16 * (a ^ 2) ^ 2) / (8 * a ^ 3 * ω) := by
      have := hc.ne'
      have := hω.ne'
      simp only [hF]
      field_simp
      ring
    rw [e, ha2, div_eq_zero_iff]
    left
    ring
  have d : HasDerivAt F (-(8 / ω)) a := by
    have h := ((((hasDerivAt_id a).const_mul 2).div_const ω).neg).add
      ((hasDerivAt_const a (ω₀ ^ 2 * ω)).div ((hasDerivAt_pow 3 a).const_mul 8)
        (mul_ne_zero (by norm_num) (pow_ne_zero 3 hc.ne')))
    refine h.congr_deriv ?_
    have e : -(2 * 1 / ω) + (0 * (8 * a ^ 3) - ω₀ ^ 2 * ω * (8 * ((3 : ℕ) * a ^ (3 - 1))))
        / (8 * a ^ 3) ^ 2 = -(2 / ω) - 3 * (ω₀ ^ 2 * ω) / (8 * (a ^ 2) ^ 2) := by
      have := hc.ne'
      have := hω.ne'
      push_cast
      field_simp
      ring
    rw [e, ha2]
    have := h₀.ne'
    have := hω.ne'
    field_simp
    ring
  have at_a : dickeSlope ω ω₀ a = 0 := by
    rw [dickeSlope, dickePerAtomSlope, ite_eq_left ((sq_div_le_iff hω h₀ hc.le).2 le_rfl),
      zero_mul]
  refine d.hasDerivWithinAt.congr (fun x hx => ?_) (at_a.trans value.symm)
  rcases eq_or_lt_of_le (show a ≤ x from hx) with rfl | h
  · exact at_a.trans value.symm
  · exact formula x h

end PhysicsMath.Optics.DickeModel
