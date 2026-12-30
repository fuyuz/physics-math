module

public import PhysicsMath.Relativity.Cosmology.HotUniverse.Recombination
public import PhysicsMath.Mathematics.ExponentialDecay

/-!
# The deuteron as the first step, and helium

The reaction `n + p ⇌ d` in equilibrium (`MassAction.lean`) gives
`n_d/(n_n n_p) = (3/4) (4πħ²/(m T))^{3/2} e^{B/T}`. With `n_p = X_p η n_γ` this is
`n_d/n_n = (12ζ(3)/√π) X_p η (T/m)^{3/2} e^{B/T}`: deuterons appear only far below the binding
energy, because there are so many photons. If all neutrons that are left at the time `t_d` end in
⁴He, the mass fraction of helium is `2 X_∞ e^{-t_d/τ_n}`.

Units with `k_B = 1`, `c = 1`.

## Physical assumptions
- Those of `MassAction.lean`: chemical equilibrium.

## Inputs
`g_n = g_p = 2`, `g_d = 3`, `m_n ≈ m_p`, `m_d ≈ 2 m_p` in the thermal wavelengths; the free protons
`n_p = X_p η n_γ`; the free decay of the neutron `Ẋ = -X/τ_n` until `t_d`; all neutrons left at
`t_d` end in ⁴He.

## Main definitions
- `deuteronRatio`, `heliumMassFraction`

## Main results
- `deuteron_massAction`
- `deuteron_ratio`
- `strictAntiOn_deuteronRatio`
- `heliumMassFraction_eq`

## Not covered
The network of nuclear reactions, the other light elements, the decay of neutrons before their
freeze-out.

## References
- R. A. Alpher, H. Bethe, G. Gamow, *The Origin of Chemical Elements*, Phys. Rev. 73, 803 (1948)
- J. Bernstein, L. S. Brown, G. Feinberg, *Cosmological helium production simplified*, Rev. Mod.
  Phys. 61, 25 (1989)
-/

@[expose] public section

open Real Set PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.IdealGases
  PhysicsMath.StatisticalMechanics.ChemicalEquilibrium

namespace PhysicsMath.Relativity.Cosmology

variable {N0 : Fin 3 → ℝ} {m ħ B Eₙ Eₚ T V ξ η X_p : ℝ}

/-- **The law of mass action for `n + p ⇌ d`** (species in the order neutron, proton, deuteron):
the equilibrium constant is `(3/4) (4πħ²/(m T))^{3/2} e^{B/T}`. -/
theorem deuteron_massAction (hm : 0 < m) (hħ : 0 < ħ) (hT : 0 < T) :
    massActionConstant (stateVolume ![m, m, 2 * m] ![2, 2, 3] (2 * π * ħ) T)
        ![Eₙ, Eₚ, Eₙ + Eₚ - B] ![-1, -1, 1] T
      = 3 / 4 * (4 * π * ħ ^ 2 / (m * T)) ^ (3 / 2 : ℝ) * exp (B / T) := by
  have hl : thermalWavelength m (2 * π * ħ) T⁻¹ = √(2 * π * ħ ^ 2 / (m * T)) * √1 := by
    rw [sqrt_one, mul_one, thermalWavelength, div_inv_eq_mul, eq_comm,
      sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, sq_sqrt (by positivity)]
    field_simp
  rw [sqrt_one, mul_one] at hl
  have h2 : thermalWavelength (2 * m) (2 * π * ħ) T⁻¹
      = thermalWavelength m (2 * π * ħ) T⁻¹ / √2 := by
    rw [thermalWavelength, thermalWavelength, div_div, ← sqrt_mul (by positivity)]
    congr 2
    ring
  have h32 : (4 * π * ħ ^ 2 / (m * T)) ^ (3 / 2 : ℝ)
      = 2 * √2 * thermalWavelength m (2 * π * ħ) T⁻¹ ^ 3 := by
    have e : 4 * π * ħ ^ 2 / (m * T) = 2 * (2 * π * ħ ^ 2 / (m * T)) := by ring
    have h3 : ∀ x : ℝ, 0 ≤ x → x ^ (3 / 2 : ℝ) = √x ^ 3 := fun x hx => by
      rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hx]
      norm_num
    have h4 : √2 ^ 3 = 2 * √2 := by
      rw [pow_succ, sq_sqrt zero_le_two]
    rw [hl, e, mul_rpow zero_le_two (by positivity), h3 2 zero_le_two, h3 _ (by positivity), h4]
  have h5 : (∑ i, ((![-1, -1, 1] : Fin 3 → ℤ) i : ℝ) * ![Eₙ, Eₚ, Eₙ + Eₚ - B] i) = -B := by
    simp [Fin.sum_univ_three]
    ring
  have hl0 : thermalWavelength m (2 * π * ħ) T⁻¹ ≠ 0 :=
    (thermalWavelength_pos hm (by positivity) (inv_pos.2 hT)).ne'
  rw [massActionConstant, h5, neg_neg, h32]
  congr 1
  simp [Fin.prod_univ_three, stateVolume, h2]
  generalize thermalWavelength m (2 * π * ħ) T⁻¹ = l at hl0 ⊢
  have hs : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  have : √2 ≠ 0 := (sqrt_pos.2 two_pos).ne'
  field_simp
  rw [hs]
  norm_num

/-- `n_d/n_n = (12ζ(3)/√π) X_p η (T/m)^{3/2} e^{B/T}`. -/
noncomputable def deuteronRatio (η X_p m B T : ℝ) : ℝ :=
  12 * zetaThree / √π * X_p * η * (T / m) ^ (3 / 2 : ℝ) * exp (B / T)

/-- **Deuterons in equilibrium**: if the mass action law holds for `n + p ⇌ d` and the free protons
have the density `X_p η n_γ`, then `n_d/n_n` is `deuteronRatio`. -/
theorem deuteron_ratio (hm : 0 < m) (hħ : 0 < ħ) (hT : 0 < T)
    (hp : particleCount N0 ![-1, -1, 1] 1 ξ / V = X_p * η * photonNumberDensity ħ T)
    (heq : reactionQuotient N0 ![-1, -1, 1] V ξ
      = massActionConstant (stateVolume ![m, m, 2 * m] ![2, 2, 3] (2 * π * ħ) T)
          ![Eₙ, Eₚ, Eₙ + Eₚ - B] ![-1, -1, 1] T) :
    particleCount N0 ![-1, -1, 1] 2 ξ / particleCount N0 ![-1, -1, 1] 0 ξ
      = deuteronRatio η X_p m B T := by
  rw [deuteron_massAction hm hħ hT] at heq
  -- the constant is positive, so no density vanishes
  have hQ : reactionQuotient N0 ![-1, -1, 1] V ξ ≠ 0 := by
    rw [heq]
    positivity
  have hne : ∀ i, particleCount N0 ![-1, -1, 1] i ξ / V ≠ 0 := fun i h0 => by
    refine hQ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    rw [h0, zero_zpow]
    fin_cases i <;> decide
  have hV : V ≠ 0 := fun h => hne 0 (by rw [h, div_zero])
  have h : particleCount N0 ![-1, -1, 1] 2 ξ / particleCount N0 ![-1, -1, 1] 0 ξ
      = reactionQuotient N0 ![-1, -1, 1] V ξ * (particleCount N0 ![-1, -1, 1] 1 ξ / V) := by
    have h0 : particleCount N0 ![-1, -1, 1] 0 ξ ≠ 0 := fun h => hne 0 (by rw [h, zero_div])
    have h1 : particleCount N0 ![-1, -1, 1] 1 ξ ≠ 0 := fun h => hne 1 (by rw [h, zero_div])
    simp only [reactionQuotient, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zpow_neg, zpow_one]
    field_simp
  rw [h, heq, hp, photonNumberDensity_eq hħ hT, deuteronRatio]
  have h32 : ∀ x : ℝ, 0 < x → x ^ (3 / 2 : ℝ) = x * √x := fun x hx => by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hx, rpow_one, sqrt_eq_rpow]
  have h4 : √(4 * π * ħ ^ 2 / (m * T)) = 2 * √π * ħ / (√m * √T) := by
    rw [sqrt_div' _ (by positivity), sqrt_mul hm.le, sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * π),
      sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), sqrt_sq hħ.le,
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]]
  have h5 : √(T / m) = √T / √m := sqrt_div hT.le _
  rw [h32 _ (by positivity), h32 _ (div_pos hT hm), h4, h5]
  have : √T ≠ 0 := (sqrt_pos.2 hT).ne'
  have : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  have : √m ≠ 0 := (sqrt_pos.2 hm).ne'
  have hsT : √T ^ 2 = T := sq_sqrt hT.le
  have hsm : √m ^ 2 = m := sq_sqrt hm.le
  have hsπ : √π ^ 2 = π := sq_sqrt pi_pos.le
  have := hħ.ne'
  have := hT.ne'
  have := hm.ne'
  have := pi_pos.ne'
  field_simp
  rw [hsπ, hsT]
  ring

/-- The ratio of deuterons to neutrons falls strictly with the temperature for `T ≤ 2B/3`. -/
theorem strictAntiOn_deuteronRatio (hη : 0 < η) (hX : 0 < X_p) (hm : 0 < m) :
    StrictAntiOn (deuteronRatio η X_p m B) (Ioc 0 (2 * B / 3)) := by
  have key : ∀ T, 0 < T → deuteronRatio η X_p m B T
      = 12 * zetaThree / √π * X_p * η / recombinationParameter 1 m B T
        * (√π / (4 * √2 * zetaThree)) := fun T hT => by
    have h1 : (T / m) ^ (3 / 2 : ℝ) = ((m / T) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [← inv_rpow (div_pos hm hT).le, inv_div]
    have h2 : (m / T) ^ (3 / 2 : ℝ) ≠ 0 := (rpow_pos_of_pos (div_pos hm hT) _).ne'
    have := zetaThree_pos.ne'
    have : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
    have : √2 ≠ 0 := (sqrt_pos.2 two_pos).ne'
    rw [deuteronRatio, recombinationParameter, h1, inv_one, neg_div, exp_neg]
    field_simp
  intro a ha c hc hac
  have h := strictMonoOn_recombinationParameter (η := 1) (mₑ := m) (B := B) one_pos hm ha hc hac
  have hz := zetaThree_pos
  have hπ : 0 < √π := sqrt_pos.2 pi_pos
  rw [key a ha.1, key c hc.1]
  refine mul_lt_mul_of_pos_right (div_lt_div_of_pos_left ?_
    (recombinationParameter_pos one_pos hm ha.1) h) ?_
  · positivity
  · have : 0 < √2 := sqrt_pos.2 two_pos
    positivity

/-- The mass fraction `2 X_∞ e^{-t_d/τ}` of helium. -/
noncomputable def heliumMassFraction (X_inf t_d τ : ℝ) : ℝ := 2 * X_inf * exp (-t_d / τ)

/-- **Helium**: let the neutron fraction `X` decay freely from `X_∞` at the time `0`, and let all
neutrons left at `t_d` end in ⁴He, `n_He = n_n/2`. Then the mass fraction `4 n_He/n_b` is
`2 X_∞ e^{-t_d/τ}`. -/
theorem heliumMassFraction_eq {X : ℝ → ℝ} {X_inf t_d τ n_b n_He : ℝ} (hb : n_b ≠ 0)
    (hX : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt X (-τ⁻¹ * X t) (Ici 0) t) (h0 : X 0 = X_inf)
    (htd : 0 ≤ t_d) (hHe : n_He = X t_d * n_b / 2) :
    4 * n_He / n_b = heliumMassFraction X_inf t_d τ := by
  rw [hHe, eq_mul_exp_neg_of_hasDerivWithinAt hX htd, h0, heliumMassFraction,
    show -τ⁻¹ * t_d = -t_d / τ by ring]
  field_simp
  ring

end PhysicsMath.Relativity.Cosmology
