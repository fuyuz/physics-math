module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.IntermediateValue
public import PhysicsMath.SoftMatter.IonTransport.NernstPlanck

/-!
# The equilibrium of Donnan

A gel or a cell that holds a fixed charge density `ρ` (in units of `e`), in contact with a
solution. Ions pass between them until the electrochemical potential is the same inside and
outside, so that the densities inside are `c_i e^{-z_i φ}`, and the inside is neutral:
`∑ z_i c_i e^{-z_i φ} + ρ = 0`. This fixes the potential `φ` of the inside exactly. For a salt
`±1` it is `arsinh(ρ/2c)`, and the osmotic pressure is `T(√(ρ² + 4c²) - 2c)`.

## Physical assumptions
The equations describe a system; they are not postulates of this file.
- **Equilibrium** between the two phases, ideal solutions: equal electrochemical potentials
  `ln c + zφ` (no flux, see `donnan_density_of_no_flux`), potentials in units of `k_B T / e`.
- **Electroneutrality** of the inside (an **approximation** for a body far larger than the Debye
  length) and of the outside, where `φ = 0`.
- **The osmotic pressure** of an ideal solution is `T` times the density (van 't Hoff; an input).

## Main definitions
- `donnanCharge`, `donnanPressure`

## Main results
- `donnan_density_of_no_flux`
- `existsUnique_donnanCharge_eq_zero`: **existence and uniqueness** of Donnan's potential
- `donnanCharge_salt_eq_zero_iff`: `φ = arsinh(ρ/2c)`
- `donnanPressure_eq_osmotic`, `donnanPressure_nonneg`, `donnanPressure_le_abs`,
  `donnanPressure_le_sq_div`, `tendsto_mul_donnanPressure`: **the osmotic pressure**

## References
- F. G. Donnan, *Theorie der Membrangleichgewichte und Membranpotentiale bei Vorhandensein von
  nicht dialysierenden Elektrolyten*, Z. Elektrochem. **17**, 572 (1911),
  doi 10.1002/bbpc.19110171405
-/

@[expose] public section

open Real Set Filter Finset
open scoped Topology

namespace PhysicsMath.SoftMatter.IonTransport

variable {ι : Type*} [Fintype ι] {z c : ι → ℝ} {ρ φ cs T : ℝ}

/-- **Ions that are in equilibrium** (no flux) between a place with `φ = 0` and one with the
potential `φ(L)` have there the density `c e^{-zφ(L)}`. -/
theorem donnan_density_of_no_flux {D z L : ℝ} {φ φ' n n' : ℝ → ℝ}
    (h : IsIonProfile D z 0 L φ φ' n n') (hD : D ≠ 0) (hL : 0 < L) (h0 : φ 0 = 0) :
    n L = n 0 * exp (-(z * φ L)) := by
  have e := (h.flux_eq_zero_iff hD hL).1 rfl
  rw [h0, mul_zero, exp_zero, mul_one] at e
  rw [e, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]

/-- **The charge density of the inside** at the potential `φ`: the ions with the densities `c_i`
outside and the fixed charge `ρ`. -/
noncomputable def donnanCharge (z c : ι → ℝ) (ρ φ : ℝ) : ℝ :=
  (∑ i, z i * (c i * exp (-(z i * φ)))) + ρ

private theorem antitone_term {z c : ℝ} (hc : 0 ≤ c) :
    Antitone fun φ => z * (c * exp (-(z * φ))) := fun a b hab => by
  rcases le_total 0 z with hz | hz
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hab hz))) hc) hz
  · exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left
      (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonpos_left hab hz))) hc) hz

private theorem strictAnti_term {z c : ℝ} (hc : 0 < c) (hz : z ≠ 0) :
    StrictAnti fun φ => z * (c * exp (-(z * φ))) := fun a b hab => by
  rcases hz.lt_or_gt with hz | hz
  · exact mul_lt_mul_of_neg_left (mul_lt_mul_of_pos_left
      (exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_neg_left hab hz))) hc) hz
  · exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
      (exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_pos_left hab hz))) hc) hz

/-- The charge density of the inside falls as its potential rises. -/
theorem strictAnti_donnanCharge (hc : ∀ i, 0 ≤ c i) (h : ∃ i, z i ≠ 0 ∧ 0 < c i) (ρ : ℝ) :
    StrictAnti (donnanCharge z c ρ) := by
  obtain ⟨j, hz, hj⟩ := h
  intro a b hab
  exact add_lt_add_left (sum_lt_sum (fun i _ => antitone_term (hc i) hab.le)
    ⟨j, mem_univ j, strictAnti_term hj hz hab⟩) ρ

private theorem donnanCharge_neg (z c : ι → ℝ) (ρ φ : ℝ) :
    donnanCharge (-z) c (-ρ) (-φ) = -donnanCharge z c ρ φ := by
  simp only [donnanCharge, Pi.neg_apply, neg_mul, mul_neg, neg_neg, sum_neg_distrib, neg_add]

private theorem tendsto_donnanCharge_atBot (hc : ∀ i, 0 ≤ c i) (h : ∃ i, 0 < z i ∧ 0 < c i)
    (ρ : ℝ) : Tendsto (donnanCharge z c ρ) atBot atTop := by
  classical
  obtain ⟨j, hz, hj⟩ := h
  have low : ∀ i, ∀ φ ≤ (0 : ℝ), min (z i) 0 * c i ≤ z i * (c i * exp (-(z i * φ))) := by
    intro i φ hφ
    rcases le_total 0 (z i) with h | h
    · rw [min_eq_right h, zero_mul]
      exact mul_nonneg h (mul_nonneg (hc i) (exp_pos _).le)
    · rw [min_eq_left h]
      refine mul_le_mul_of_nonpos_left (mul_le_of_le_one_right (hc i) (exp_le_one_iff.2 ?_)) h
      exact neg_nonpos.2 (mul_nonneg_of_nonpos_of_nonpos h hφ)
  have hjt : Tendsto (fun φ => z j * (c j * exp (-(z j * φ)))) atBot atTop := by
    refine ((tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp
      (tendsto_id.const_mul_atBot hz))).const_mul_atTop hj).const_mul_atTop hz
  have e : donnanCharge z c ρ = fun φ => z j * (c j * exp (-(z j * φ)))
      + (∑ i ∈ univ.erase j, z i * (c i * exp (-(z i * φ))) + ρ) := by
    funext φ
    rw [donnanCharge, ← add_sum_erase _ _ (mem_univ j), add_assoc]
  rw [e]
  refine tendsto_atTop_add_right_of_le' atBot
    ((∑ i ∈ univ.erase j, min (z i) 0 * c i) + ρ) hjt ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with φ hφ
  exact add_le_add_left (sum_le_sum fun i _ => low i φ hφ) ρ

/-- **Donnan's potential exists and is unique** if ions of both signs are present: exactly one
potential makes the inside neutral. -/
theorem existsUnique_donnanCharge_eq_zero (hc : ∀ i, 0 ≤ c i) (hp : ∃ i, 0 < z i ∧ 0 < c i)
    (hm : ∃ i, z i < 0 ∧ 0 < c i) (ρ : ℝ) : ∃! φ, donnanCharge z c ρ φ = 0 := by
  have htop : Tendsto (donnanCharge z c ρ) atTop atBot := by
    have h := tendsto_donnanCharge_atBot (z := -z) hc
      (hm.imp fun i hi => ⟨by simpa using hi.1, hi.2⟩) (-ρ)
    refine (tendsto_neg_atTop_atBot.comp (h.comp tendsto_neg_atTop_atBot)).congr fun φ => ?_
    rw [Function.comp_apply, Function.comp_apply, donnanCharge_neg, neg_neg]
  have hcont : Continuous (donnanCharge z c ρ) := by
    unfold donnanCharge
    fun_prop
  obtain ⟨φ, hφ⟩ := hcont.surjective' (tendsto_donnanCharge_atBot hc hp ρ) htop 0
  obtain ⟨j, hz, hj⟩ := hp
  have hmono := strictAnti_donnanCharge hc ⟨j, hz.ne', hj⟩ ρ
  exact ⟨φ, hφ, fun ψ hψ => hmono.injective (hψ.trans hφ.symm)⟩

/-! ### A salt `±1` -/

/-- **Donnan's potential for a salt** with the density `c` outside: `arsinh(ρ/2c)`. -/
theorem donnanCharge_salt_eq_zero_iff (hc : 0 < cs) :
    donnanCharge ![1, -1] ![cs, cs] ρ φ = 0 ↔ φ = arsinh (ρ / (2 * cs)) := by
  have e : donnanCharge ![1, -1] ![cs, cs] ρ φ = ρ - 2 * cs * sinh φ := by
    simp only [donnanCharge, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, neg_one_mul, neg_neg, sinh_eq]
    ring
  rw [e, sub_eq_zero]
  constructor
  · intro h
    rw [h, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hc.ne'), arsinh_sinh]
  · intro h
    rw [h, sinh_arsinh, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hc.ne')]

/-- **The osmotic pressure of Donnan**, `T(√(ρ² + 4c²) - 2c)`. -/
noncomputable def donnanPressure (T cs ρ : ℝ) : ℝ := T * (√(ρ ^ 2 + 4 * cs ^ 2) - 2 * cs)

/-- It is `T` times the number of mobile ions inside, minus that outside. -/
theorem donnanPressure_eq_osmotic (hc : 0 < cs) (T ρ : ℝ) :
    T * (cs * exp (-arsinh (ρ / (2 * cs))) + cs * exp (arsinh (ρ / (2 * cs))) - 2 * cs)
      = donnanPressure T cs ρ := by
  have h : √(ρ ^ 2 + 4 * cs ^ 2) = 2 * cs * √(1 + (ρ / (2 * cs)) ^ 2) := by
    have e : ρ ^ 2 + 4 * cs ^ 2 = (2 * cs) ^ 2 * (1 + (ρ / (2 * cs)) ^ 2) := by
      have := hc.ne'
      field_simp
      ring
    rw [e, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
  have h' := cosh_arsinh (ρ / (2 * cs))
  rw [cosh_eq] at h'
  rw [donnanPressure, h, ← h']
  ring

private theorem two_mul_le_sqrt (cs ρ : ℝ) : 2 * cs ≤ √(ρ ^ 2 + 4 * cs ^ 2) :=
  le_sqrt_of_sq_le (by nlinarith [sq_nonneg ρ])

/-- The pressure is not negative. -/
theorem donnanPressure_nonneg (hT : 0 ≤ T) (cs ρ : ℝ) : 0 ≤ donnanPressure T cs ρ :=
  mul_nonneg hT (sub_nonneg.2 (two_mul_le_sqrt cs ρ))

/-- The pressure is at most `T|ρ|`, that of the counterions alone. -/
theorem donnanPressure_le_abs (hT : 0 ≤ T) (hc : 0 ≤ cs) (ρ : ℝ) :
    donnanPressure T cs ρ ≤ T * |ρ| := by
  refine mul_le_mul_of_nonneg_left (sub_le_iff_le_add.2 ?_) hT
  refine sqrt_le_iff.2 ⟨add_nonneg (abs_nonneg _) (by positivity), ?_⟩
  nlinarith [sq_abs ρ, mul_nonneg (abs_nonneg ρ) hc]

private theorem donnanPressure_eq_div (hc : 0 < cs) (T ρ : ℝ) :
    donnanPressure T cs ρ = T * ρ ^ 2 / (√(ρ ^ 2 + 4 * cs ^ 2) + 2 * cs) := by
  have h : 0 < √(ρ ^ 2 + 4 * cs ^ 2) + 2 * cs :=
    add_pos_of_nonneg_of_pos (sqrt_nonneg _) (by positivity)
  have e := sq_sqrt (show 0 ≤ ρ ^ 2 + 4 * cs ^ 2 by positivity)
  rw [donnanPressure, eq_div_iff h.ne']
  linear_combination T * e

/-- With much salt the pressure is at most `Tρ²/4c`. -/
theorem donnanPressure_le_sq_div (hT : 0 ≤ T) (hc : 0 < cs) (ρ : ℝ) :
    donnanPressure T cs ρ ≤ T * ρ ^ 2 / (4 * cs) := by
  rw [donnanPressure_eq_div hc]
  refine div_le_div_of_nonneg_left (mul_nonneg hT (sq_nonneg _)) (by positivity) ?_
  linarith [two_mul_le_sqrt cs ρ]

/-- **With much salt the pressure is `Tρ²/4c`**: `c` times the pressure tends to `Tρ²/4`. -/
theorem tendsto_mul_donnanPressure (T ρ : ℝ) :
    Tendsto (fun cs => cs * donnanPressure T cs ρ) atTop (𝓝 (T * ρ ^ 2 / 4)) := by
  have h : Tendsto (fun cs : ℝ => T * ρ ^ 2 / (√((ρ / cs) ^ 2 + 4) + 2)) atTop
      (𝓝 (T * ρ ^ 2 / (√(0 ^ 2 + 4) + 2))) := by
    refine tendsto_const_nhds.div ((((tendsto_const_nhds.div_atTop tendsto_id).pow 2).add_const
      4).sqrt.add_const 2) ?_
    positivity
  have e : √((0 : ℝ) ^ 2 + 4) = 2 := by
    rw [show (0 : ℝ) ^ 2 + 4 = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  rw [e, show (2 : ℝ) + 2 = 4 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with cs hc
  have e' : √(ρ ^ 2 + 4 * cs ^ 2) = cs * √((ρ / cs) ^ 2 + 4) := by
    have e'' : ρ ^ 2 + 4 * cs ^ 2 = cs ^ 2 * ((ρ / cs) ^ 2 + 4) := by
      have := hc.ne'
      field_simp
    rw [e'', sqrt_mul (sq_nonneg _), sqrt_sq hc.le]
  have h' : √((ρ / cs) ^ 2 + 4) + 2 ≠ 0 := by positivity
  rw [donnanPressure_eq_div hc, e', mul_comm 2 cs, ← mul_add]
  have := hc.ne'
  field_simp

end PhysicsMath.SoftMatter.IonTransport
