module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.PauliMatrices
public import PhysicsMath.QuantumMechanics.DrivenSystems.Prethermalization.Heating

/-!
# A ring of spins in an oscillating field

A ring of `L ≥ 2` spins one half with

  `H t = -g ∑_x σᶻ_x σᶻ_(x+1) - b cos(2π t / T) ∑_x σˣ_x`.

The average is the first term, the drive the second. With the weight `κ₀ = 1` both have at most the
strength `J = max(2 e² |g|, e |b|)`, **the same for all `L`**. So the theorems of `Heating.lean`
apply with constants that do not depend on the size of the ring.

For `b = g > 0` and a frequency with `ħ ω ≥ 10⁷ g`, `ω = 2π / T`: up to the time `10¹⁰⁰ ħ / g` the
mean energy of the bonds changes by at most `g / 25` per site. The number `10⁷` is large because
the constants of the proof are not optimal.

## Inputs
The Hamiltonian of the ring.

## Main definitions
- `ringBonds g`, `ringField b`: the two potentials

## Main results
- `isDrive_ringDrive`: the conditions of a drive
- `hasStrength_ringBonds`, `hasStrength_ringField`
- `abs_ring_energy_change_le`: the concrete bound
-/

@[expose] public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace PhysicsMath.QuantumMechanics.DrivenSystems

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.QuantumMechanics.Foundations
open PhysicsMath.StatisticalMechanics.LinearResponse PhysicsMath.Mathematics LocalPotential

variable {L : ℕ} [NeZero L]

/-- The operator of the Pauli matrix `σ_i` at the site `x` of the ring. -/
noncomputable def ringSpin (i : Fin 3) (x : ZMod L) : Op (fun _ : ZMod L => Fin 2) :=
  onSite (Q := fun _ : ZMod L => Fin 2) x (pauliSigma i)

theorem isSelfAdjoint_ringSpin (i : Fin 3) (x : ZMod L) : IsSelfAdjoint (ringSpin i x) := by
  rw [IsSelfAdjoint, ringSpin, ← map_star, star_eq_conjTranspose, conjTranspose_pauliSigma]

theorem norm_ringSpin_le (i : Fin 3) (x : ZMod L) : ‖ringSpin i x‖ ≤ 1 := by
  refine CStarRing.norm_le_one_of_mem_unitary (Unitary.mem_iff.2 ?_)
  have h : ringSpin i x * ringSpin i x = 1 := by
    rw [ringSpin, ← map_mul, pauliSigma_mul_self, map_one]
  rw [(isSelfAdjoint_ringSpin i x).star_eq]
  exact ⟨h, h⟩

/-- The bonds `-g σᶻ_x σᶻ_(x+1)` of the ring. -/
noncomputable def ringBonds (g : ℝ) : LocalPotential (fun _ : ZMod L => Fin 2) :=
  ofTerms (fun x : ZMod L => {x, x + 1}) (fun x => (-g : ℂ) • (ringSpin 2 x * ringSpin 2 (x + 1)))
    (fun x => ((((isSupportedOn_onSite x _).mono (by simp)).mul
      ((isSupportedOn_onSite (x + 1) _).mono (by simp))).smul _))
    (fun x => insert_nonempty _ _)

/-- The field `-b σˣ_x` on every site. -/
noncomputable def ringField (b : ℝ) : LocalPotential (fun _ : ZMod L => Fin 2) :=
  ofTerms (fun x : ZMod L => {x}) (fun x => (-b : ℂ) • ringSpin 1 x)
    (fun x => (isSupportedOn_onSite x _).smul _) (fun x => singleton_nonempty x)

variable [Fact (1 < L)]

theorem isHermitian_ringBonds (g : ℝ) : (ringBonds (L := L) g).IsHermitian := by
  refine isHermitian_ofTerms fun x => ?_
  have hne : x ≠ x + 1 := by simp
  have hc : Commute (ringSpin 2 x) (ringSpin 2 (x + 1)) :=
    (isSupportedOn_onSite x _).commute (isSupportedOn_onSite (x + 1) _)
      (disjoint_singleton.2 hne)
  have h := (isSelfAdjoint_ringSpin 2 x).commute_iff (isSelfAdjoint_ringSpin 2 (x + 1))
  refine IsSelfAdjoint.smul ?_ (h.1 hc)
  rw [IsSelfAdjoint, star_neg, Complex.star_def, Complex.conj_ofReal]

omit [Fact (1 < L)] in
theorem isHermitian_ringField (b : ℝ) : (ringField (L := L) b).IsHermitian := by
  refine isHermitian_ofTerms fun x => IsSelfAdjoint.smul ?_ (isSelfAdjoint_ringSpin 1 x)
  rw [IsSelfAdjoint, star_neg, Complex.star_def, Complex.conj_ofReal]

/-- **The ring in an oscillating field** is a drive: `D` the bonds, `V t = cos(2πt/T)` times the
field. -/
theorem isDrive_ringDrive (g b : ℝ) {T : ℝ} (hT : T ≠ 0) :
    IsDrive T (ringBonds (L := L) g)
      (fun t => Real.cos (2 * Real.pi / T * t) • ringField b) := by
  have hper : ∀ t, 2 * Real.pi / T * (t + T) = 2 * Real.pi / T * t + 2 * Real.pi := fun t => by
    field_simp
  refine ⟨isHermitian_ringBonds g, fun t => (isHermitian_ringField b).smul _,
    (Real.continuous_cos.comp (continuous_const_mul _)).smul continuous_const, fun t => ?_, ?_⟩
  · simp only [hper, Real.cos_add_two_pi]
  have hc : 2 * Real.pi / T ≠ 0 := div_ne_zero (by positivity) hT
  have e : 2 * Real.pi / T * T = 2 * Real.pi := div_mul_cancel₀ _ hT
  rw [intervalIntegral.integral_smul_const,
    intervalIntegral.integral_comp_mul_left _ hc, mul_zero, e, integral_cos, Real.sin_two_pi,
    Real.sin_zero, sub_zero, smul_zero, zero_smul]

omit [Fact (1 < L)] in
/-- `‖D‖₁ ≤ 2 e² |g|`: every site lies on two bonds. -/
theorem hasStrength_ringBonds (g : ℝ) :
    (ringBonds (L := L) g).HasStrength 1 (2 * (Real.exp 2 * |g|)) := by
  refine hasStrength_ofTerms fun y => ?_
  have hsub : (univ.filter fun x : ZMod L => y ∈ ({x, x + 1} : Finset (ZMod L)))
      ⊆ {y, y - 1} := fun x hx => by
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at hx ⊢
    rcases hx with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, add_sub_cancel_right])
  refine (sum_le_card_nsmul _ _ (Real.exp 2 * |g|) fun x _ => ?_).trans ?_
  · have h1 : ‖(-g : ℂ) • (ringSpin 2 x * ringSpin 2 (x + 1))‖ ≤ |g| := by
      rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_of_le_one_right (abs_nonneg g) ((norm_mul_le _ _).trans ?_)
      refine (mul_le_mul (norm_ringSpin_le _ _) (norm_ringSpin_le _ _) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
    refine mul_le_mul (Real.exp_le_exp.2 ?_) h1 (norm_nonneg _) (Real.exp_pos _).le
    rw [one_mul]
    exact_mod_cast card_le_two
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (card_le_card hsub).trans card_le_two) (by positivity)

omit [Fact (1 < L)] in
/-- `‖field‖₁ ≤ e |b|`. -/
theorem hasStrength_ringField (b : ℝ) :
    (ringField (L := L) b).HasStrength 1 (Real.exp 1 * |b|) := by
  refine hasStrength_ofTerms fun y => ?_
  have e : (univ.filter fun x : ZMod L => y ∈ ({x} : Finset (ZMod L))) = {y} := by
    ext x
    simp [eq_comm]
  rw [e, sum_singleton, card_singleton, Nat.cast_one, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg b) (norm_ringSpin_le _ _)

/-- **A concrete bound.** For `b = g > 0` and `ħ ω ≥ 10⁷ g` with `ω = 2π / T`, up to the time
`10¹⁰⁰ ħ / g` the mean energy of the bonds changes by at most `g / 25` per site, in every state and
for every length of the ring. -/
theorem abs_ring_energy_change_le {g ħ T : ℝ} (hg : 0 < g) (hħ : 0 < ħ) (hT : 0 < T)
    (hfreq : 10 ^ 7 * g ≤ ħ * (2 * Real.pi / T)) (m : ℕ) (hm : m * T ≤ 10 ^ 100 * ħ / g)
    {ψ : EuclideanSpace ℂ (Config fun _ : ZMod L => Fin 2)} (hψ : ‖ψ‖ = 1) :
    |expectation (toEuclideanCLM (𝕜 := ℂ) (total (ringBonds (L := L) g)))
          (propagator ħ (isDrive_ringDrive (L := L) g g hT.ne').observable (m * T) ψ)
        - expectation (toEuclideanCLM (𝕜 := ℂ) (total (ringBonds (L := L) g))) ψ|
      ≤ L * (g / 25) := by
  have he1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
  have he2 : Real.exp 2 < 7.4 := by
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [e]
    nlinarith [Real.exp_pos 1]
  have hD : (ringBonds (L := L) g).HasStrength 1 (15 * g) :=
    (hasStrength_ringBonds g).mono le_rfl (by rw [abs_of_pos hg]; nlinarith)
  have hV : ∀ t, (Real.cos (2 * Real.pi / T * t) • ringField (L := L) g).HasStrength 1 (15 * g) :=
    fun t => by
      refine ((hasStrength_ringField g).rsmul _).mono le_rfl ?_
      refine (mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)).trans ?_
      rw [abs_of_pos hg]
      nlinarith
  have hgT : 10 ^ 7 * (g * T) ≤ 6.3 * ħ := by
    rw [← mul_div_assoc, le_div_iff₀ hT] at hfreq
    nlinarith [Real.pi_lt_d2]
  have hfast : 256 * (400 : ℕ) * T * (15 * g) ≤ 1 * ħ := by
    push_cast
    nlinarith
  have h := (isDrive_ringDrive (L := L) g g hT.ne').abs_energy_change_le hħ hT
    (J := 15 * g) (κ₀ := 1) (by positivity) one_pos (N := 400) (by norm_num) hfast hD hV m hψ
  rw [ZMod.card] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have h1 : 256 * T * (15 * g) ^ 2 / (ħ * 1) ≤ g * (37 / 1000) := by
    rw [mul_one, div_le_iff₀ hħ]
    nlinarith [mul_le_mul_of_nonneg_left hgT hg.le]
  have h2 : 3 * ((15 * g) ^ 2 / (ħ * 1)) * (1 / 2) ^ 400 * (m * T) ≤ g * (1 / 1000) := by
    refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
    have e : 3 * ((15 * g) ^ 2 / (ħ * 1)) * (1 / 2) ^ 400 * (10 ^ 100 * ħ / g)
        = g * (675 * 10 ^ 100 * (1 / 2) ^ 400) := by
      field_simp
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hg.le
    have h3 : (675 : ℝ) * 10 ^ 100 * 1000 ≤ 2 ^ 400 := by
      have h4 : (675 : ℝ) * 10 ^ 100 * 1000 ≤ 10 ^ 120 := by
        rw [mul_right_comm, pow_add (10 : ℝ) 100 20, mul_comm ((10 : ℝ) ^ 100)]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      refine h4.trans ?_
      rw [pow_mul (10 : ℝ) 3 40, pow_mul (2 : ℝ) 10 40]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) 40
    rw [div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
    generalize (2 : ℝ) ^ 400 = a at h3 ⊢
    linarith
  exact (add_le_add h1 h2).trans (by linarith)

end PhysicsMath.QuantumMechanics.DrivenSystems
