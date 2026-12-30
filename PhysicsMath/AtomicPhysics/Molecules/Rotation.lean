module

public import PhysicsMath.Mathematics.AngularPolySquare
public import PhysicsMath.Mathematics.RotorSums
public import PhysicsMath.Mathematics.SolidHarmonicOrthogonality

/-!
# Rotation of a diatomic molecule

A rigid rotor has the energy `H = L²/(2I)`. A solid harmonic of degree `l` is a state with the
energy `ħ² l(l+1)/(2I)`, and there are at least `2l + 1` independent ones. Lines between
neighbouring levels are equidistant. With `Θ = ħ²/(2 I k_B)` the partition function is
`Z = Σ (2l+1) e^{-l(l+1)Θ/T}`: the rotation has the classical energy `k_B T` and heat capacity
`k_B` at high temperature, and freezes out at low temperature. For two identical protons the
states of odd `l` go with the three symmetric spin states (ortho), those of even `l` with the one
antisymmetric state (para).

## Physical assumptions
The inputs describe the system; no postulate is added: a molecule as a rigid rotor with moment of
inertia `I`; thermal equilibrium with the canonical weights `e^{-E/k_B T}`, each state counted
once; for hydrogen two protons of spin `1/2` whose total wave function is antisymmetric under their
exchange, which gives the spin weights `3` for odd and `1` for even `l`. The states are the
homogeneous polynomials, standing for functions on the sphere.

## Main results
- `rotorHamiltonian_solidHarmonic`: **`H Y_l = (ħ² l(l+1)/(2I)) Y_l`**
- `rotor_line_frequency`: the lines `ω = ħ(l+1)/I`
- `tendsto_rotorPartition`: `Z Θ/T → 1`
- `tendsto_rotorMeanEnergy_div`, `tendsto_rotorHeatCapacity_atTop`: **equipartition**
- `tendsto_rotorHeatCapacity_zero`: the rotation freezes out
- `tendsto_orthoParaRatio_atTop`, `tendsto_orthoParaRatio_zero`: **`3 : 1`** at high temperature,
  only parahydrogen at low temperature

## Not covered
That the solid harmonics are all the states (completeness on the sphere) and that there are no
more than `2l + 1` for each `l`; the coupling of rotation and vibration, electronic angular
momentum, the slow conversion between ortho- and parahydrogen.

## References
- D. M. Dennison, *A note on the specific heat of the hydrogen molecule*, Proc. R. Soc. Lond. A
  **115**, 483 (1927)
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §82, §86
-/

@[expose] public section

open Filter Topology MvPolynomial Module

namespace PhysicsMath.AtomicPhysics.Molecules

open Mathematics

/-- **The Hamiltonian of the rigid rotor** `L²/(2I)`, `L = -iħ x × ∇`, on polynomials. -/
noncomputable def rotorHamiltonian (ħ I : ℝ) (p : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  ((ħ ^ 2 / (2 * I) : ℝ) : ℂ) • ∑ i, angularPoly i (angularPoly i p)

/-- The level `ħ² l(l+1)/(2I)`. -/
noncomputable def rotorLevel (ħ I : ℝ) (l : ℕ) : ℝ := ħ ^ 2 * (l * (l + 1)) / (2 * I)

/-- **The levels of the rigid rotor**: a solid harmonic of degree `l` is an eigenstate with the
energy `ħ² l(l+1)/(2I)`. -/
theorem rotorHamiltonian_solidHarmonic (ħ I : ℝ) {l : ℕ} {p : MvPolynomial (Fin 3) ℂ}
    (hp : IsSolidHarmonic l p) :
    rotorHamiltonian ħ I p = (rotorLevel ħ I l : ℂ) • p := by
  rw [rotorHamiltonian, hp.sum_angularPoly_angularPoly, smul_smul, rotorLevel]
  congr 1
  push_cast
  ring

/-- **There are at least `2l + 1` states in the level `l`.** -/
theorem two_mul_add_one_le_finrank_rotorStates (l : ℕ) :
    2 * l + 1 ≤ finrank ℂ (solidHarmonics l) :=
  two_mul_add_one_le_finrank_solidHarmonics l

/-- The parity of a state of the level `l` is `(-1)^l`: under the exchange of the two nuclei,
`x → -x`. -/
theorem polyFun_neg_of_isHomogeneous {l : ℕ} {p : MvPolynomial (Fin 3) ℂ}
    (hp : p.IsHomogeneous l) (x : EuclideanSpace ℝ (Fin 3)) :
    polyFun p (-x) = (-1) ^ l * polyFun p x := by
  have h := polyFun_smul hp (-1) x
  rwa [neg_one_smul, Complex.ofReal_neg, Complex.ofReal_one] at h

/-- **The rotational lines**: the transition between the levels `l + 1` and `l` (the dipole
selection rule `Δl = ±1`, see `Transitions/SelectionRules.lean`) has the frequency
`ω = ħ(l+1)/I`: the lines are equidistant. -/
theorem rotor_line_frequency {ħ I : ℝ} (hħ : ħ ≠ 0) (hI : I ≠ 0) (l : ℕ) :
    (rotorLevel ħ I (l + 1) - rotorLevel ħ I l) / ħ = ħ * (l + 1) / I := by
  rw [rotorLevel, rotorLevel]
  push_cast
  field_simp
  ring

/-! ### Thermal equilibrium -/

/-- The **partition function** `Z = Σ (2l+1) e^{-l(l+1)Θ/T}`. -/
noncomputable def rotorPartition (Θ T : ℝ) : ℝ := rotorMoment 1 0 0 (Θ / T)

theorem rotorPartition_eq_tsum (Θ T : ℝ) :
    rotorPartition Θ T = ∑' l : ℕ, (2 * l + 1) * Real.exp (-(l * (l + 1) * (Θ / T))) := by
  refine tsum_congr fun l => ?_
  rw [one_mul, add_zero, rotorTerm, pow_zero, one_mul]

/-- The mean energy of the rotation, `k_B Θ Σ l(l+1)(2l+1) e^{..} / Z`. -/
noncomputable def rotorMeanEnergy (kB Θ T : ℝ) : ℝ :=
  kB * Θ * (rotorMoment 1 0 1 (Θ / T) / rotorPartition Θ T)

/-- The heat capacity of the rotation, `k_B (Θ/T)² (⟨e²⟩ - ⟨e⟩²)` with `e = l(l+1)`. -/
noncomputable def rotorHeatCapacity (kB Θ T : ℝ) : ℝ :=
  kB * (Θ / T) ^ 2 * (rotorMoment 1 0 2 (Θ / T) / rotorPartition Θ T
    - (rotorMoment 1 0 1 (Θ / T) / rotorPartition Θ T) ^ 2)

/-- The term `l = 0`, or `m = 0`, gives a positive sum. -/
private theorem rotorMoment_zero_pos {a : ℕ} (ha : 0 < a) (p : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < rotorMoment a p 0 x := by
  refine (summable_rotorTerm_progression hx ha p 0).tsum_pos (fun m => rotorTerm_nonneg _ _ _) 0 ?_
  unfold rotorTerm
  positivity

/-- **The heat capacity is the derivative of the mean energy.** -/
theorem hasDerivAt_rotorMeanEnergy (kB : ℝ) {Θ T : ℝ} (hΘ : 0 < Θ) (hT : 0 < T) :
    HasDerivAt (rotorMeanEnergy kB Θ) (rotorHeatCapacity kB Θ T) T := by
  have hx : 0 < Θ / T := div_pos hΘ hT
  have hZ := (rotorMoment_zero_pos one_pos 0 hx).ne'
  have hd : HasDerivAt (fun T => Θ / T) (-(Θ / T ^ 2)) T := by
    have h := (hasDerivAt_inv hT.ne').const_mul Θ
    simp only [← div_eq_mul_inv] at h
    exact h.congr_deriv (by ring)
  have h1 := (hasDerivAt_rotorMoment one_pos 0 1 hx).comp T hd
  have h0 := (hasDerivAt_rotorMoment one_pos 0 0 hx).comp T hd
  have h := (h1.div h0 hZ).const_mul (kB * Θ)
  refine h.congr_deriv ?_
  simp only [Function.comp_apply, rotorHeatCapacity, rotorPartition]
  have := hT.ne'
  field_simp

private theorem tendsto_div_atTop_zero_right {Θ : ℝ} (hΘ : 0 < Θ) :
    Tendsto (fun T : ℝ => Θ / T) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with T hT
  exact div_pos hΘ hT

private theorem tendsto_div_zero_atTop {Θ : ℝ} (hΘ : 0 < Θ) :
    Tendsto (fun T : ℝ => Θ / T) (𝓝[>] 0) atTop := by
  simp only [div_eq_mul_inv]
  exact tendsto_inv_nhdsGT_zero.const_mul_atTop hΘ

/-- **At high temperature** `Z ≈ T/Θ`. -/
theorem tendsto_rotorPartition {Θ : ℝ} (hΘ : 0 < Θ) :
    Tendsto (fun T => Θ / T * rotorPartition Θ T) atTop (𝓝 1) := by
  have h := (tendsto_pow_mul_rotorMoment one_pos 0 0).comp (tendsto_div_atTop_zero_right hΘ)
  simp only [zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, div_one] at h
  exact h

/-- **Equipartition**: the mean energy of the rotation approaches `k_B T`. -/
theorem tendsto_rotorMeanEnergy_div {kB Θ : ℝ} (hkB : kB ≠ 0) (hΘ : 0 < Θ) :
    Tendsto (fun T => rotorMeanEnergy kB Θ T / (kB * T)) atTop (𝓝 1) := by
  have h1 := (tendsto_pow_mul_rotorMoment one_pos 0 1).comp (tendsto_div_atTop_zero_right hΘ)
  simp only [Nat.factorial_one, Nat.cast_one, div_one] at h1
  have h := h1.div (tendsto_rotorPartition hΘ) one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hZ : rotorPartition Θ T ≠ 0 := (rotorMoment_zero_pos one_pos 0 (div_pos hΘ hT)).ne'
  simp only [Pi.div_apply, Function.comp_apply, rotorMeanEnergy]
  have := hT.ne'
  have := hΘ.ne'
  simp only [div_pow]
  field_simp
  ring

/-- **Equipartition**: the heat capacity of the rotation approaches `k_B`. -/
theorem tendsto_rotorHeatCapacity_atTop (kB : ℝ) {Θ : ℝ} (hΘ : 0 < Θ) :
    Tendsto (rotorHeatCapacity kB Θ) atTop (𝓝 kB) := by
  have h1 := (tendsto_pow_mul_rotorMoment one_pos 0 1).comp (tendsto_div_atTop_zero_right hΘ)
  have h2 := (tendsto_pow_mul_rotorMoment one_pos 0 2).comp (tendsto_div_atTop_zero_right hΘ)
  simp only [Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, div_one] at h1 h2
  have h0 := tendsto_rotorPartition hΘ
  have h := ((h2.div h0 one_ne_zero).sub ((h1.div h0 one_ne_zero).pow 2)).const_mul kB
  have e : kB * (2 / 1 - (1 / 1) ^ 2) = kB := by norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hZ : rotorPartition Θ T ≠ 0 := (rotorMoment_zero_pos one_pos 0 (div_pos hΘ hT)).ne'
  simp only [Pi.div_apply, Function.comp_apply, rotorHeatCapacity]
  have := hT.ne'
  have := hΘ.ne'
  simp only [div_pow]
  field_simp
  ring

/-- `Z ≥ 1`: the ground state. -/
private theorem one_le_rotorMoment {x : ℝ} (hx : 0 < x) : 1 ≤ rotorMoment 1 0 0 x := by
  have h := (summable_rotorTerm_progression hx one_pos 0 0).le_tsum 0
    fun m _ => rotorTerm_nonneg _ _ _
  simpa [rotorTerm, rotorMoment] using h

private theorem tendsto_sq_mul_exp_neg_two :
    Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-(2 * (x - 1)))) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_id.const_mul_atTop (two_pos (α := ℝ)))).const_mul (Real.exp 2 / 4)
  rw [mul_zero] at h
  refine h.congr fun x => ?_
  have e : Real.exp (-(2 * (x - 1))) = Real.exp 2 * Real.exp (-(2 * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [Function.comp_apply, id_eq, e]
  ring

/-- **At low temperature the rotation freezes out**: the heat capacity tends to `0`. -/
theorem tendsto_rotorHeatCapacity_zero (kB : ℝ) {Θ : ℝ} (hΘ : 0 < Θ) :
    Tendsto (rotorHeatCapacity kB Θ) (𝓝[>] 0) (𝓝 0) := by
  set f : ℝ → ℝ := fun x => kB * x ^ 2 * (rotorMoment 1 0 2 x / rotorMoment 1 0 0 x
    - (rotorMoment 1 0 1 x / rotorMoment 1 0 0 x) ^ 2) with hf
  suffices h : Tendsto f atTop (𝓝 0) from h.comp (tendsto_div_zero_atTop hΘ)
  have hsmall : ∀ k : ℕ, k ≠ 0 → Tendsto (fun x => x * (rotorMoment 1 0 k x
      / rotorMoment 1 0 0 x)) atTop (𝓝 0) ∧
      Tendsto (fun x => x ^ 2 * (rotorMoment 1 0 k x / rotorMoment 1 0 0 x)) atTop (𝓝 0) := by
    intro k hk
    have hnn : ∀ x : ℝ, 0 ≤ rotorMoment 1 0 k x := fun x =>
      tsum_nonneg fun m => rotorTerm_nonneg _ _ _
    have h2 : Tendsto (fun x => x ^ 2 * (rotorMoment 1 0 k x / rotorMoment 1 0 0 x)) atTop
        (𝓝 0) := by
      have hb := tendsto_sq_mul_exp_neg_two.mul_const (rotorMoment 1 0 k 1)
      rw [zero_mul] at hb
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with x hx
        exact mul_nonneg (sq_nonneg _)
          (div_nonneg (hnn x) (zero_le_one.trans (one_le_rotorMoment hx)))
      · filter_upwards [eventually_ge_atTop 1] with x hx
        have h0 := one_le_rotorMoment (one_pos.trans_le hx)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact (div_le_self (hnn x) h0).trans (rotorMoment_le_exp_mul one_pos 0 hk hx)
    refine ⟨?_, h2⟩
    have h := h2.mul tendsto_inv_atTop_zero
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have := hx.ne'
    field_simp
  have h := (((hsmall 2 two_ne_zero).2.sub ((hsmall 1 one_ne_zero).1.pow 2)).const_mul kB)
  have e : kB * (0 - 0 ^ 2) = 0 := by ring
  rw [e] at h
  refine h.congr fun x => ?_
  rw [hf]
  ring

/-! ### Ortho- and parahydrogen -/

/-- The ratio of the numbers of ortho- and paramolecules: three spin states times the levels of
odd `l` over one spin state times the levels of even `l`. -/
noncomputable def orthoParaRatio (Θ T : ℝ) : ℝ :=
  3 * rotorMoment 2 1 0 (Θ / T) / rotorMoment 2 0 0 (Θ / T)

/-- **At high temperature the ratio of ortho- to parahydrogen is `3 : 1`.** -/
theorem tendsto_orthoParaRatio_atTop {Θ : ℝ} (hΘ : 0 < Θ) :
    Tendsto (orthoParaRatio Θ) atTop (𝓝 3) := by
  have h : ∀ p : ℕ, Tendsto (fun T => Θ / T * rotorMoment 2 p 0 (Θ / T)) atTop (𝓝 (1 / 2)) := by
    intro p
    have h := (tendsto_pow_mul_rotorMoment two_pos p 0).comp (tendsto_div_atTop_zero_right hΘ)
    simp only [zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, Nat.cast_ofNat] at h
    exact h
  have hr := ((h 1).const_mul 3).div (h 0) (by norm_num)
  have e : (3 : ℝ) * (1 / 2) / (1 / 2) = 3 := by norm_num
  rw [e] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have h0 := (rotorMoment_zero_pos two_pos 0 (div_pos hΘ hT)).ne'
  have := hT.ne'
  have := hΘ.ne'
  simp only [Pi.div_apply, orthoParaRatio]
  field_simp

/-- **At low temperature only parahydrogen is left.** -/
theorem tendsto_orthoParaRatio_zero {Θ : ℝ} (hΘ : 0 < Θ) :
    Tendsto (orthoParaRatio Θ) (𝓝[>] 0) (𝓝 0) := by
  set f : ℝ → ℝ := fun x => 3 * rotorMoment 2 1 0 x / rotorMoment 2 0 0 x with hf
  suffices h : Tendsto f atTop (𝓝 0) from h.comp (tendsto_div_zero_atTop hΘ)
  have hnn : ∀ p k x, 0 ≤ rotorMoment 2 p k x := fun p k x =>
    tsum_nonneg fun m => rotorTerm_nonneg _ _ _
  -- the odd levels start at `l = 1`
  have hodd : ∀ x : ℝ, 0 < x → rotorMoment 2 1 0 x ≤ rotorMoment 2 1 1 x := by
    intro x hx
    refine (summable_rotorTerm_progression hx two_pos 1 0).tsum_le_tsum (fun m => ?_)
      (summable_rotorTerm_progression hx two_pos 1 1)
    have h1 : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_left 1 (2 * m)
    unfold rotorTerm
    rw [pow_zero, pow_one]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (Real.exp_pos _).le
    nlinarith
  have heven : ∀ x : ℝ, 0 < x → 1 ≤ rotorMoment 2 0 0 x := by
    intro x hx
    have h := (summable_rotorTerm_progression hx two_pos 0 0).le_tsum 0
      fun m _ => rotorTerm_nonneg _ _ _
    simpa [rotorTerm, rotorMoment] using h
  have hb : Tendsto (fun x : ℝ => 3 * (Real.exp (-(2 * (x - 1))) * rotorMoment 2 1 1 1)) atTop
      (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => Real.exp (-(2 * (x - 1)))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_atTop_add_const_right _ (-1) tendsto_id).const_mul_atTop two_pos)
    have h' := (h.mul_const (rotorMoment 2 1 1 1)).const_mul 3
    rwa [zero_mul, mul_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · filter_upwards with x
    exact div_nonneg (mul_nonneg (by norm_num) (hnn _ _ _)) (hnn _ _ _)
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hx0 : 0 < x := one_pos.trans_le hx
    refine (div_le_self (mul_nonneg (by norm_num) (hnn _ _ _)) (heven x hx0)).trans ?_
    exact mul_le_mul_of_nonneg_left
      ((hodd x hx0).trans (rotorMoment_le_exp_mul two_pos 1 one_ne_zero hx)) (by norm_num)

end PhysicsMath.AtomicPhysics.Molecules
