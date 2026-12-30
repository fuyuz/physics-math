module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.Mathematics.BoseIntegrals
public import PhysicsMath.Relativity.Cosmology.FLRW
public import PhysicsMath.StatisticalMechanics.ChemicalEquilibrium.Saha
public import PhysicsMath.StatisticalMechanics.IdealGases.BlackBody

/-!
# The recombination of hydrogen in equilibrium

Light at the temperature `T` contains `n_γ = 2ζ(3)T³/(π²ħ³)` photons per volume. With
`n_b = η n_γ` protons and atoms, Saha's equation (`Saha.lean`) has
`S = (√π/(4√2 ζ(3))) η⁻¹ (m_e/T)^{3/2} e^{-B/T}`. For `T ≤ 2B/3` the ionized fraction grows
strictly with `T`: it falls during the expansion.

Units with `k_B = 1`, `c = 1`.

## Physical assumptions
- Those of `Saha.lean` and `BlackBody.lean`: equilibrium of the light and of the reaction.

## Inputs
The ratio `η` of protons and atoms to photons, which does not change; the temperature `T ∝ 1/a`.

## Main definitions
- `zetaThree`, `photonNumberDensity`, `recombinationParameter`, `ionizedFraction`

## Main results
- `photonNumberDensity_eq`, `ofReal_zetaThree`
- `sahaParameter_photons`
- `strictMonoOn_recombinationParameter`, `strictMonoOn_ionizedFraction`
- `ionizedFraction_lt_of_expansion`
- `ionizedFraction_eq_half_iff`

## Not covered
Atoms are formed more slowly than equilibrium demands (Peebles): recombination goes through excited
states and is delayed by the light of the transitions, so the true ionized fraction stays larger at
late times. Helium.

## References
- M. N. Saha, *Ionization in the solar chromosphere*, Philos. Mag. 40, 472 (1920)
- P. J. E. Peebles, *Recombination of the Primeval Plasma*, Astrophys. J. 153, 1 (1968)
-/

@[expose] public section

open Real MeasureTheory Set PhysicsMath.Mathematics
  PhysicsMath.StatisticalMechanics.IdealGases PhysicsMath.StatisticalMechanics.ChemicalEquilibrium

namespace PhysicsMath.Relativity.Cosmology

/-- Apéry's constant `ζ(3) = ∑ 1/n³`. -/
noncomputable def zetaThree : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ 3

/-- The number of photons per volume in light at the temperature `T`: the density of modes times
the mean number of photons in a mode, integrated over the frequencies (`c = 1`). -/
noncomputable def photonNumberDensity (ħ T : ℝ) : ℝ :=
  ∫ ω in Ioi 0, photonModeDensity 1 ω / (exp (ħ * ω / T) - 1)

/-- **The number of photons** is `n_γ = 2ζ(3)T³/(π²ħ³)`. -/
theorem photonNumberDensity_eq {ħ T : ℝ} (hħ : 0 < ħ) (hT : 0 < T) :
    photonNumberDensity ħ T = 2 * zetaThree * T ^ 3 / (π ^ 2 * ħ ^ 3) := by
  have hb : 0 < ħ / T := div_pos hħ hT
  have h : ∀ ω : ℝ, photonModeDensity 1 ω / (exp (ħ * ω / T) - 1)
      = (π ^ 2 * (ħ / T) ^ 2)⁻¹ * ((ħ / T * ω) ^ 2 / (exp (ħ / T * ω) - 1)) := fun ω => by
    have := hħ.ne'
    have := hT.ne'
    rw [photonModeDensity, div_mul_eq_mul_div ħ T ω, one_pow, mul_one, mul_comm (π ^ 2),
      div_eq_mul_inv (ω ^ 2)]
    field_simp
  have hI : ∫ x in Ioi (0 : ℝ), x ^ 2 / (exp x - 1) = 2 * zetaThree := by
    have h1 := integral_rpow_div_exp_sub_one (s := 3) (by norm_num)
    have h2 : (3 : ℝ) - 1 = (2 : ℕ) := by norm_num
    have hG : Gamma 3 = 2 := by
      rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    have h3 : ∑' n : ℕ, 1 / (n : ℝ) ^ (3 : ℝ) = zetaThree :=
      tsum_congr fun n => by rw [← rpow_natCast (n : ℝ) 3, Nat.cast_ofNat]
    simp only [h2, rpow_natCast] at h1
    rw [h1, hG, h3]
  rw [photonNumberDensity, setIntegral_congr_fun measurableSet_Ioi (fun ω _ => h ω),
    integral_const_mul, integral_comp_mul_left_Ioi (fun x => x ^ 2 / (exp x - 1)) 0 hb, mul_zero,
    hI, smul_eq_mul]
  have := hħ.ne'
  have := hT.ne'
  field_simp

private theorem summable_one_div_cube : Summable fun n : ℕ => 1 / (n : ℝ) ^ 3 :=
  summable_one_div_nat_pow.2 (by norm_num)

/-- `1 ≤ ζ(3) ≤ 2`. -/
theorem zetaThree_mem_Icc : zetaThree ∈ Icc (1 : ℝ) 2 := by
  constructor
  · have h := summable_one_div_cube.le_tsum 1 fun n _ => by positivity
    simpa [zetaThree] using h
  · have h2 := hasSum_zeta_two
    have hle : zetaThree ≤ π ^ 2 / 6 := by
      rw [← h2.tsum_eq]
      refine summable_one_div_cube.tsum_le_tsum (fun n => ?_) h2.summable
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ this (by norm_num))
    have : π ^ 2 ≤ 3.15 ^ 2 := pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 2
    linarith

/-- Apéry's constant is the value of Riemann's zeta function at `3`. -/
theorem ofReal_zetaThree : (zetaThree : ℂ) = riemannZeta 3 := by
  have h := zeta_nat_eq_tsum_of_gt_one (k := 3) (by norm_num)
  rw [Nat.cast_ofNat] at h
  rw [h, zetaThree, Complex.ofReal_tsum]
  exact tsum_congr fun n => by push_cast; rfl

theorem zetaThree_pos : 0 < zetaThree := one_pos.trans_le zetaThree_mem_Icc.1

/-- `S = (√π/(4√2 ζ(3))) η⁻¹ (m_e/T)^{3/2} e^{-B/T}`, Saha's parameter at `n_b = η n_γ`. -/
noncomputable def recombinationParameter (η mₑ B T : ℝ) : ℝ :=
  √π / (4 * √2 * zetaThree) * η⁻¹ * (mₑ / T) ^ (3 / 2 : ℝ) * exp (-B / T)

/-- Saha's parameter at the density `η n_γ` is `recombinationParameter`: `ħ` drops out. -/
theorem sahaParameter_photons {η mₑ ħ B T : ℝ} (hη : 0 < η) (hm : 0 < mₑ) (hħ : 0 < ħ)
    (hT : 0 < T) :
    sahaParameter (η * photonNumberDensity ħ T) mₑ ħ B T = recombinationParameter η mₑ B T := by
  have h32 : ∀ x : ℝ, 0 < x → x ^ (3 / 2 : ℝ) = x * √x := fun x hx => by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hx, rpow_one, sqrt_eq_rpow]
  have h1 : √(mₑ * T / (2 * π * ħ ^ 2)) = √mₑ * √T / (√2 * √π * ħ) := by
    rw [sqrt_div' _ (by positivity), sqrt_mul hm.le, sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π),
      sqrt_mul zero_le_two, sqrt_sq hħ.le]
  have h2 : √(mₑ / T) = √mₑ / √T := sqrt_div hm.le _
  have hz := zetaThree_pos.ne'
  rw [sahaParameter, recombinationParameter, photonNumberDensity_eq hħ hT,
    h32 _ (by positivity), h32 _ (div_pos hm hT), h1, h2]
  have : √T ≠ 0 := (sqrt_pos.2 hT).ne'
  have : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  have : √2 ≠ 0 := (sqrt_pos.2 two_pos).ne'
  have := hħ.ne'
  have := hη.ne'
  have := hT.ne'
  have := pi_pos.ne'
  field_simp
  rw [sq_sqrt hT.le, sq_sqrt pi_pos.le]
  ring

theorem recombinationParameter_pos {η mₑ B T : ℝ} (hη : 0 < η) (hm : 0 < mₑ) (hT : 0 < T) :
    0 < recombinationParameter η mₑ B T := by
  have := zetaThree_pos
  unfold recombinationParameter
  have := div_pos hm hT
  positivity

/-- **`S` grows strictly with the temperature** for `T ≤ 2B/3`. -/
theorem strictMonoOn_recombinationParameter {η mₑ B : ℝ} (hη : 0 < η) (hm : 0 < mₑ) :
    StrictMonoOn (recombinationParameter η mₑ B) (Ioc 0 (2 * B / 3)) := by
  set C := √π / (4 * √2 * zetaThree) * η⁻¹ with hC
  have hC0 : 0 < C := by
    have := zetaThree_pos
    positivity
  set L : ℝ → ℝ := fun T => log C + 3 / 2 * (log mₑ - log T) - B / T with hL
  have hlog : ∀ T, 0 < T → log (recombinationParameter η mₑ B T) = L T := fun T hT => by
    have h1 : 0 < (mₑ / T) ^ (3 / 2 : ℝ) := rpow_pos_of_pos (div_pos hm hT) _
    rw [recombinationParameter, ← hC, log_mul (mul_pos hC0 h1).ne' (exp_ne_zero _),
      log_mul hC0.ne' h1.ne', log_rpow (div_pos hm hT), log_div hm.ne' hT.ne', log_exp, hL]
    ring
  have hd : ∀ T, 0 < T → HasDerivAt L (3 / 2 * -T⁻¹ - (0 * T - B * 1) / T ^ 2) T :=
    fun T hT => by
      have h1 := (((hasDerivAt_log hT.ne').const_sub (log mₑ)).const_mul (3 / 2)).const_add (log C)
      have h2 := (hasDerivAt_const T B).fun_div (hasDerivAt_id T) hT.ne'
      refine (h1.fun_sub h2).congr_deriv ?_
      simp only [id_eq]
  have hmono : StrictMonoOn L (Ioc 0 (2 * B / 3)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc _ _)
      (f' := fun T => 3 / 2 * -T⁻¹ - (0 * T - B * 1) / T ^ 2)
      (fun T hT => (hd T hT.1).continuousAt.continuousWithinAt)
      (fun T hT => (hd T (interior_subset hT).1).hasDerivWithinAt) fun T hT => ?_
    rw [interior_Ioc] at hT
    have hT0 := hT.1
    have h : 3 / 2 * -T⁻¹ - (0 * T - B * 1) / T ^ 2 = (B - 3 / 2 * T) / T ^ 2 := by
      have := hT0.ne'
      field_simp
      ring
    rw [h]
    exact div_pos (by linarith [hT.2]) (pow_pos hT0 2)
  intro a ha b hb hab
  refine (log_lt_log_iff (recombinationParameter_pos hη hm ha.1)
    (recombinationParameter_pos hη hm hb.1)).1 ?_
  rw [hlog a ha.1, hlog b hb.1]
  exact hmono ha hb hab

/-- The ionized fraction of hydrogen in equilibrium with `n_b = η n_γ` at the temperature `T`. -/
noncomputable def ionizedFraction (η mₑ B T : ℝ) : ℝ :=
  sahaFraction (recombinationParameter η mₑ B T)

/-- The ionized fraction grows strictly with the temperature for `T ≤ 2B/3`. -/
theorem strictMonoOn_ionizedFraction {η mₑ B : ℝ} (hη : 0 < η) (hm : 0 < mₑ) :
    StrictMonoOn (ionizedFraction η mₑ B) (Ioc 0 (2 * B / 3)) :=
  strictMonoOn_sahaFraction.comp (strictMonoOn_recombinationParameter hη hm) fun _ hT =>
    recombinationParameter_pos hη hm hT.1

/-- **The ionized fraction falls during the expansion**, `T = T₀/a`. -/
theorem ionizedFraction_lt_of_expansion {η mₑ B T₀ t₁ t₂ : ℝ} (a : ScaleFactor) (hη : 0 < η)
    (hm : 0 < mₑ) (hT₀ : 0 < T₀) (ht₁ : t₁ ∈ a.times) (ht₂ : t₂ ∈ a.times)
    (ha : a.toFun t₁ < a.toFun t₂) (hB : T₀ / a.toFun t₁ ≤ 2 * B / 3) :
    ionizedFraction η mₑ B (T₀ / a.toFun t₂) < ionizedFraction η mₑ B (T₀ / a.toFun t₁) := by
  have h : T₀ / a.toFun t₂ < T₀ / a.toFun t₁ := div_lt_div_of_pos_left hT₀ (a.pos _ ht₁) ha
  exact strictMonoOn_ionizedFraction hη hm ⟨div_pos hT₀ (a.pos _ ht₂), h.le.trans hB⟩
    ⟨div_pos hT₀ (a.pos _ ht₁), hB⟩ h

/-- Half of the atoms are ionized exactly if `S = 1/2`. -/
theorem ionizedFraction_eq_half_iff {η mₑ B T : ℝ} (hη : 0 < η) (hm : 0 < mₑ) (hT : 0 < T) :
    ionizedFraction η mₑ B T = 1 / 2 ↔ recombinationParameter η mₑ B T = 1 / 2 := by
  have hS := recombinationParameter_pos (B := B) hη hm hT
  obtain ⟨-, -, h⟩ := sahaFraction_spec hS
  refine ⟨fun hx => ?_, fun hS2 => ?_⟩
  · rw [← h, ← ionizedFraction, hx]
    norm_num
  · rw [ionizedFraction, hS2, ← eq_sahaFraction (x := 1 / 2) ⟨by norm_num, by norm_num⟩
      (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)]

end PhysicsMath.Relativity.Cosmology
