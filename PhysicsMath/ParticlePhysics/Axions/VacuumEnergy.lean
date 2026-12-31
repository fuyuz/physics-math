module

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Order.Compact
public import PhysicsMath.Mathematics.CosSinCombination
public import PhysicsMath.ParticlePhysics.ChiralSymmetry.LightMesons

/-!
# The energy of the vacuum at the angle `θ`

For `n` light quarks with the masses `m_i` the neutral mesons of the chiral model are described by
`U = diag (e^{iφ_1}, ..., e^{iφ_n})`, the angle `θ` of the strong interaction by the condition
`det U = e^{iθ}`, that is `∑ φ_i = θ`, and the potential is `-f²B ∑ m_i cos φ_i`. The energy of
the vacuum `E(θ)` is its smallest value. It is periodic and even, it is smallest at `θ = 0`, and
for positive masses only at the multiples of `2π`. If one quark has no mass, it does not depend on
`θ`: the angle cannot be observed. For two flavours (Di Vecchia, Veneziano)
`E(θ) = -f²B √(m_u² + m_d² + 2 m_u m_d cos θ)`.

## Physical assumptions
The chiral Lagrangian at **tree level** is an input, as in `ChiralSymmetry/LightMesons.lean`. The
anomaly gives the ninth meson a mass; taking it to be very heavy **fixes the determinant**
`det U = e^{iθ}` (input). Only the neutral mesons, the diagonal matrices `U`, are considered.

## Main definitions
- `phasePotential f B m φ`, `thetaEnergy f B m θ`

## Main results
- `mesonPotential_diagonal`: it is the potential of the chiral model on diagonal matrices
- `thetaEnergy_isLeast`: the smallest value is attained
- `thetaEnergy_periodic`, `thetaEnergy_neg`, `thetaEnergy_zero_le`
- `thetaEnergy_eq_zero_angle_iff`
- `thetaEnergy_of_massless`
- `thetaEnergy_two`, `thetaEnergy_two_sin`, `not_differentiableAt_thetaEnergy_pi`

## Not covered
That no unitary matrix with `det U = e^{iθ}` that is not diagonal has a lower energy; loops; the
electric dipole moment of the neutron.

## References
- P. Di Vecchia, G. Veneziano, *Chiral dynamics in the large N limit*, Nucl. Phys. B **171**,
  253 (1980), doi 10.1016/0550-3213(80)90370-3
-/

@[expose] public section

open Real Set Matrix PhysicsMath.Mathematics PhysicsMath.ParticlePhysics.ChiralSymmetry

namespace PhysicsMath.ParticlePhysics.Axions

variable {ι : Type*} [Fintype ι] {f B θ : ℝ} {m : ι → ℝ}

/-- The potential `-f²B ∑ m_i cos φ_i` of the phases of the neutral mesons. -/
noncomputable def phasePotential (f B : ℝ) (m φ : ι → ℝ) : ℝ :=
  -(f ^ 2 * B) * ∑ i, m i * cos (φ i)

/-- **The energy of the vacuum** at the angle `θ`: the smallest value of the potential over the
phases with `∑ φ_i = θ`. -/
noncomputable def thetaEnergy (f B : ℝ) (m : ι → ℝ) (θ : ℝ) : ℝ :=
  sInf (phasePotential f B m '' {φ | ∑ i, φ i = θ})

/-- On diagonal unitary matrices the potential of the chiral model is `phasePotential`, and the
determinant is the exponential of the sum of the phases. -/
theorem mesonPotential_diagonal (f B : ℝ) (m φ : Fin 3 → ℝ) :
    mesonPotential f B m (diagonal fun i => Complex.exp (φ i * Complex.I)) = phasePotential f B m φ
      ∧ (diagonal fun i => Complex.exp (φ i * Complex.I)).det
        = Complex.exp ((∑ i, φ i : ℝ) * Complex.I) := by
  constructor
  · rw [mesonPotential_eq, phasePotential, quarkMassMatrix, diagonal_mul_diagonal, trace_diagonal,
      Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · rw [det_diagonal, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

private theorem phasePotential_congr {φ ψ : ι → ℝ} (h : ∀ i, cos (φ i) = cos (ψ i)) :
    phasePotential f B m φ = phasePotential f B m ψ := by
  simp only [phasePotential, h]

/-- **The smallest value is attained.** -/
theorem thetaEnergy_isLeast [Nonempty ι] (f B : ℝ) (m : ι → ℝ) (θ : ℝ) :
    IsLeast (phasePotential f B m '' {φ | ∑ i, φ i = θ}) (thetaEnergy f B m θ) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set g : (ι → ℝ) → ι → ℝ := fun ψ =>
    Function.update ψ i₀ (θ - ∑ i ∈ Finset.univ.erase i₀, ψ i) with hg
  have hsum : ∀ ψ, ∑ i, g ψ i = θ := fun ψ => by
    rw [hg, Finset.sum_update_of_mem (Finset.mem_univ i₀), Finset.sdiff_singleton_eq_erase]
    ring
  have himage : phasePotential f B m '' {φ | ∑ i, φ i = θ}
      = (fun ψ => phasePotential f B m (g ψ)) '' univ.pi fun _ => Icc (-π) π := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨φ, hφ, rfl⟩
      set ψ : ι → ℝ := fun i => toIocMod two_pi_pos (-π) (φ i) with hψ
      have hbox : ψ ∈ univ.pi fun _ : ι => Icc (-π) π := fun i _ => by
        have h := toIocMod_mem_Ioc two_pi_pos (-π) (φ i)
        exact ⟨h.1.le, h.2.trans_eq (by ring)⟩
      have hk : ∀ i, ψ i = φ i - toIocDiv two_pi_pos (-π) (φ i) * (2 * π) := fun i => by
        rw [← zsmul_eq_mul, self_sub_toIocDiv_zsmul]
      refine ⟨ψ, hbox, phasePotential_congr fun i => ?_⟩
      rcases eq_or_ne i i₀ with rfl | hi
      · have h : g ψ i = φ i + (∑ j ∈ Finset.univ.erase i,
            toIocDiv two_pi_pos (-π) (φ j) : ℤ) * (2 * π) := by
          have h1 := Finset.add_sum_erase _ φ (Finset.mem_univ i)
          rw [show ∑ j, φ j = θ from hφ] at h1
          simp only [hg, Function.update_self, hk, Finset.sum_sub_distrib, Int.cast_sum,
            Finset.sum_mul]
          linarith
        rw [h, cos_add_int_mul_two_pi]
      · simp only [hg, Function.update_of_ne hi, hk, cos_sub_int_mul_two_pi]
    · rintro _ ⟨ψ, -, rfl⟩
      exact ⟨g ψ, hsum ψ, rfl⟩
  have hcont : Continuous fun ψ => phasePotential f B m (g ψ) := by
    have hg' : Continuous g := continuous_id.update i₀
      (continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i))
    unfold phasePotential
    fun_prop
  have hc : IsCompact (phasePotential f B m '' {φ | ∑ i, φ i = θ}) := by
    rw [himage]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image hcont
  refine hc.isLeast_sInf (Nonempty.image _ ⟨g 0, hsum 0⟩)

/-- The energy of the vacuum is periodic with the period `2π`. -/
theorem thetaEnergy_periodic (f B : ℝ) (m : ι → ℝ) :
    Function.Periodic (thetaEnergy f B m) (2 * π) := by
  classical
  intro θ
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have h : ∀ θ, thetaEnergy f B m θ = 0 := fun θ => by
      have h0 : phasePotential f B m = fun _ => 0 := by
        funext φ
        simp [phasePotential]
      rw [thetaEnergy, h0]
      rcases eq_empty_or_nonempty {φ : ι → ℝ | ∑ i, φ i = θ} with h | h
      · rw [h, image_empty, Real.sInf_empty]
      · rw [h.image_const, csInf_singleton]
    rw [h, h]
  have shift : ∀ (θ c : ℝ) (k : ℤ), c = k * (2 * π) →
      phasePotential f B m '' {φ | ∑ i, φ i = θ}
        ⊆ phasePotential f B m '' {φ | ∑ i, φ i = θ + c} := by
    rintro θ c k hc _ ⟨φ, hφ, rfl⟩
    refine ⟨φ + Pi.single i₀ c, ?_, phasePotential_congr fun i => ?_⟩
    · simp only [mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
        Finset.mem_univ, ite_true]
      exact congrArg (· + c) hφ
    · rcases eq_or_ne i i₀ with rfl | hi
      · rw [Pi.add_apply, Pi.single_eq_same, hc, cos_add_int_mul_two_pi]
      · rw [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
  have h1 := shift θ (2 * π) 1 (by simp)
  have h2 := shift (θ + 2 * π) (-(2 * π)) (-1) (by simp)
  rw [add_neg_cancel_right] at h2
  exact congrArg sInf (h2.antisymm h1)

/-- The energy of the vacuum is even in `θ`. -/
theorem thetaEnergy_neg (f B : ℝ) (m : ι → ℝ) (θ : ℝ) :
    thetaEnergy f B m (-θ) = thetaEnergy f B m θ := by
  have h : ∀ θ, phasePotential f B m '' {φ | ∑ i, φ i = θ}
      ⊆ phasePotential f B m '' {φ | ∑ i, φ i = -θ} := by
    rintro θ _ ⟨φ, hφ, rfl⟩
    refine ⟨-φ, ?_, phasePotential_congr fun i => cos_neg _⟩
    simp only [mem_ofPred_eq, Pi.neg_apply, Finset.sum_neg_distrib]
    exact congrArg Neg.neg hφ
  have h2 := h (-θ)
  rw [neg_neg] at h2
  exact congrArg sInf (h2.antisymm (h θ))

private theorem neg_sum_le_phasePotential (hB : 0 ≤ B) (hm : ∀ i, 0 ≤ m i) (φ : ι → ℝ) :
    -(f ^ 2 * B) * ∑ i, m i ≤ phasePotential f B m φ :=
  mul_le_mul_of_nonpos_left (Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hm i)
    (cos_le_one _)) (neg_nonpos.2 (mul_nonneg (sq_nonneg f) hB))

private theorem thetaEnergy_eq_of_cos [Nonempty ι] (hB : 0 ≤ B) (hm : ∀ i, 0 ≤ m i)
    {φ : ι → ℝ} (hφ : ∑ i, φ i = θ) (hc : ∀ i, m i * cos (φ i) = m i) :
    thetaEnergy f B m θ = -(f ^ 2 * B) * ∑ i, m i := by
  have hv : phasePotential f B m φ = -(f ^ 2 * B) * ∑ i, m i := by simp only [phasePotential, hc]
  refine le_antisymm (hv ▸ (thetaEnergy_isLeast f B m θ).2 ⟨φ, hφ, rfl⟩) ?_
  obtain ⟨ψ, -, hψ⟩ := (thetaEnergy_isLeast f B m θ).1
  exact hψ ▸ neg_sum_le_phasePotential hB hm ψ

/-- At `θ = 0` the energy is `-f²B ∑ m_i`. -/
theorem thetaEnergy_zero [Nonempty ι] (hB : 0 ≤ B) (hm : ∀ i, 0 ≤ m i) :
    thetaEnergy f B m 0 = -(f ^ 2 * B) * ∑ i, m i :=
  thetaEnergy_eq_of_cos (φ := 0) hB hm (by simp) (by simp)

/-- **The energy is smallest at `θ = 0`.** -/
theorem thetaEnergy_zero_le [Nonempty ι] (hB : 0 ≤ B) (hm : ∀ i, 0 ≤ m i) (θ : ℝ) :
    thetaEnergy f B m 0 ≤ thetaEnergy f B m θ := by
  obtain ⟨ψ, -, hψ⟩ := (thetaEnergy_isLeast f B m θ).1
  rw [thetaEnergy_zero hB hm, ← hψ]
  exact neg_sum_le_phasePotential hB hm ψ

/-- **For positive quark masses only the multiples of `2π` have the energy of `θ = 0`.** -/
theorem thetaEnergy_eq_zero_angle_iff [Nonempty ι] (hf : f ≠ 0) (hB : 0 < B)
    (hm : ∀ i, 0 < m i) (θ : ℝ) :
    thetaEnergy f B m θ = thetaEnergy f B m 0 ↔ ∃ k : ℤ, θ = k * (2 * π) := by
  have hm' : ∀ i, 0 ≤ m i := fun i => (hm i).le
  constructor
  · intro h
    obtain ⟨φ, hφ, hv⟩ := (thetaEnergy_isLeast f B m θ).1
    rw [h, thetaEnergy_zero hB.le hm', phasePotential] at hv
    have hc : f ^ 2 * B ≠ 0 := (mul_pos (pow_two_pos_of_ne_zero hf) hB).ne'
    have hs := mul_left_cancel₀ (neg_ne_zero.2 hc) hv
    have h1 : ∀ i, ∃ k : ℤ, k * (2 * π) = φ i := fun i => by
      have hi := (Finset.sum_eq_sum_iff_of_le fun j _ =>
        mul_le_of_le_one_right (hm' j) (cos_le_one (φ j))).1 hs i (Finset.mem_univ i)
      exact (cos_eq_one_iff _).1 (mul_left_cancel₀ (hm i).ne' (hi.trans (mul_one _).symm))
    choose k hk using h1
    refine ⟨∑ i, k i, ?_⟩
    rw [Int.cast_sum, Finset.sum_mul]
    simp only [hk]
    exact hφ.symm
  · rintro ⟨k, rfl⟩
    rw [← zero_add ((k : ℝ) * (2 * π))]
    exact (thetaEnergy_periodic f B m).int_mul k 0

/-- **With a massless quark the energy does not depend on `θ`**: the phase of that quark takes up
the whole angle. -/
theorem thetaEnergy_of_massless (hB : 0 ≤ B) (hm : ∀ i, 0 ≤ m i) {i₀ : ι} (h0 : m i₀ = 0)
    (θ : ℝ) : thetaEnergy f B m θ = -(f ^ 2 * B) * ∑ i, m i := by
  classical
  have : Nonempty ι := ⟨i₀⟩
  refine thetaEnergy_eq_of_cos (φ := Pi.single i₀ θ) hB hm (by simp) fun i => ?_
  rcases eq_or_ne i i₀ with rfl | hi
  · rw [h0, zero_mul]
  · rw [Pi.single_eq_of_ne hi, cos_zero, mul_one]

/-! ### Two flavours -/

/-- **Two flavours** (Di Vecchia, Veneziano):
`E(θ) = -f²B √(m_u² + m_d² + 2 m_u m_d cos θ)`. -/
theorem thetaEnergy_two (hB : 0 ≤ B) (m : Fin 2 → ℝ) (θ : ℝ) :
    thetaEnergy f B m θ = -(f ^ 2 * B) * √(m 0 ^ 2 + m 1 ^ 2 + 2 * m 0 * m 1 * cos θ) := by
  have hc : 0 ≤ f ^ 2 * B := mul_nonneg (sq_nonneg f) hB
  have hsq : (m 0 + m 1 * cos θ) ^ 2 + (m 1 * sin θ) ^ 2
      = m 0 ^ 2 + m 1 ^ 2 + 2 * m 0 * m 1 * cos θ := by
    linear_combination m 1 ^ 2 * sin_sq_add_cos_sq θ
  have hG := isGreatest_cos_sin_combination (m 0 + m 1 * cos θ) (m 1 * sin θ)
  rw [hsq] at hG
  have hv : ∀ φ : Fin 2 → ℝ, ∑ i, φ i = θ → phasePotential f B m φ
      = -(f ^ 2 * B) * ((m 0 + m 1 * cos θ) * cos (φ 0) + (m 1 * sin θ) * sin (φ 0)) := by
    intro φ hφ
    rw [Fin.sum_univ_two] at hφ
    rw [phasePotential, Fin.sum_univ_two, show φ 1 = θ - φ 0 by linarith, cos_sub]
    ring
  refine (thetaEnergy_isLeast f B m θ).unique ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := hG.1
    have hs : ∑ i, (![x, θ - x] : Fin 2 → ℝ) i = θ := by simp [Fin.sum_univ_two]
    refine ⟨![x, θ - x], hs, ?_⟩
    rw [hv _ hs, cons_val_zero]
    exact congrArg _ hx
  · rintro _ ⟨φ, hφ, rfl⟩
    rw [hv φ hφ]
    exact mul_le_mul_of_nonpos_left (hG.2 ⟨φ 0, rfl⟩) (neg_nonpos.2 hc)

/-- With `m_π² = B (m_u + m_d)`:
`E(θ) = -f² m_π² √(1 - 4 m_u m_d/(m_u + m_d)² sin²(θ/2))`. -/
theorem thetaEnergy_two_sin (hB : 0 ≤ B) {m : Fin 3 → ℝ} (hm : 0 < m 0 + m 1) (θ : ℝ) :
    thetaEnergy f B ![m 0, m 1] θ = -(f ^ 2 * mesonMassSq B m 0 1)
      * √(1 - 4 * m 0 * m 1 / (m 0 + m 1) ^ 2 * sin (θ / 2) ^ 2) := by
  have hs : sin (θ / 2) ^ 2 = (1 - cos θ) / 2 := by
    rw [sin_sq_eq_half_sub, mul_div_cancel₀ θ two_ne_zero]
    ring
  have h : m 0 ^ 2 + m 1 ^ 2 + 2 * m 0 * m 1 * cos θ
      = (m 0 + m 1) ^ 2 * (1 - 4 * m 0 * m 1 / (m 0 + m 1) ^ 2 * sin (θ / 2) ^ 2) := by
    rw [hs]
    field_simp
    ring
  rw [thetaEnergy_two hB]
  simp only [cons_val_zero, cons_val_one]
  rw [h, sqrt_mul (sq_nonneg _), sqrt_sq hm.le, mesonMassSq]
  ring

/-- For two quarks of the same mass `E(θ) = -2 f²B m |cos (θ/2)|`. -/
theorem thetaEnergy_two_equal (hB : 0 ≤ B) {μ : ℝ} (hμ : 0 ≤ μ) (θ : ℝ) :
    thetaEnergy f B ![μ, μ] θ = -(2 * (f ^ 2 * B) * μ) * |cos (θ / 2)| := by
  have h : μ ^ 2 + μ ^ 2 + 2 * μ * μ * cos θ = (2 * μ * cos (θ / 2)) ^ 2 := by
    have hc : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
      rw [← cos_two_mul, mul_div_cancel₀ θ two_ne_zero]
    rw [hc]
    ring
  rw [thetaEnergy_two hB]
  simp only [cons_val_zero, cons_val_one]
  rw [h, sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two hμ)]
  ring

/-- **The kink at `θ = π`** for two quarks of the same mass. -/
theorem not_differentiableAt_thetaEnergy_pi (hf : f ≠ 0) (hB : 0 < B) {μ : ℝ} (hμ : 0 < μ) :
    ¬DifferentiableAt ℝ (thetaEnergy f B ![μ, μ]) π := by
  have hc : -(2 * (f ^ 2 * B) * μ) ≠ 0 := by
    have := pow_two_pos_of_ne_zero hf
    exact neg_ne_zero.2 (by positivity)
  intro h
  have hcos : HasDerivAt (fun θ => cos (θ / 2)) (-sin (π / 2) * (1 / 2)) π :=
    ((hasDerivAt_id' π).div_const 2).cos
  refine not_differentiableAt_abs_of_hasDerivAt hcos cos_pi_div_two (by simp) ?_
  refine (h.const_mul (-(2 * (f ^ 2 * B) * μ))⁻¹).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun θ => ?_)
  simp only [thetaEnergy_two_equal hB.le hμ.le, inv_mul_cancel_left₀ hc]

end PhysicsMath.ParticlePhysics.Axions
