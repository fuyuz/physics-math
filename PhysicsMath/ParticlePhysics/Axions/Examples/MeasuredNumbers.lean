module

public import PhysicsMath.ParticlePhysics.Axions.PecceiQuinn

/-!
# The mass of the axion with measured numbers

For `f_a = 10¹² GeV = 10¹⁵ MeV` the mass of the axion of `PecceiQuinn.lean` lies between `5.7`
and `6.1 μeV`. The axion is a **hypothetical** particle; none has been observed, and the value of
`f_a` is chosen.

## Physical assumptions
Those of `PecceiQuinn.lean`. **Inputs**: the mass of the neutral pion, `134.9 MeV` to `135.1 MeV`,
the pion decay constant, `92 MeV` to `93 MeV`, and the ratio `m_u/m_d` of the quark masses, `0.45`
to `0.57`.

## Main results
- `axion_mass_measured`
-/

@[expose] public section

open Real PhysicsMath.ParticlePhysics.ChiralSymmetry

namespace PhysicsMath.ParticlePhysics.Axions

/-- For `f_a = 10¹⁵ MeV` the mass of the axion is between `5.7` and `6.1 μeV`
(`1 μeV = 10⁻¹² MeV`). -/
theorem axion_mass_measured {f B mpi : ℝ} {m : Fin 3 → ℝ} (hB : 0 ≤ B) (hmd : 0 < m 1)
    (hratio : m 0 / m 1 ∈ Set.Icc (0.45 : ℝ) 0.57) (hpi : mesonMassSq B m 0 1 = mpi ^ 2)
    (hmpi : mpi ∈ Set.Icc (134.9 : ℝ) 135.1) (hf : f ∈ Set.Icc (92 : ℝ) 93) :
    √(axionMassSq f B ![m 0, m 1] (10 ^ 15)) ∈ Set.Ioo (5.7e-12 : ℝ) 6.1e-12 := by
  set z := m 0 / m 1 with hz
  have hz0 : 0 < z := lt_of_lt_of_le (by norm_num) hratio.1
  have hmu : m 0 = z * m 1 := by rw [hz, div_mul_cancel₀ _ hmd.ne']
  have hsum : 0 < m 0 + m 1 := by
    rw [hmu]
    positivity
  have h := axionMassSq_mul_sq (f := f) (fa := 10 ^ 15) hB (by norm_num) hsum
  have hmass : m 0 * m 1 / (m 0 + m 1) ^ 2 = z / (1 + z) ^ 2 := by
    rw [hmu]
    field_simp
    ring
  rw [hmass, hpi] at h
  have hw : z / (1 + z) ^ 2 ∈ Set.Icc (0.214 : ℝ) 0.232 := by
    have h1 : 0 < (1 + z) ^ 2 := by positivity
    constructor
    · rw [le_div_iff₀ h1]
      nlinarith [hratio.1, hratio.2]
    · rw [div_le_iff₀ h1]
      nlinarith [hratio.1, hratio.2]
  have hlo : (134.9 : ℝ) ^ 2 * 92 ^ 2 * 0.214 ≤ mpi ^ 2 * f ^ 2 * (z / (1 + z) ^ 2) :=
    mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by norm_num) hmpi.1 2)
      (pow_le_pow_left₀ (by norm_num) hf.1 2) (by positivity) (by positivity)) hw.1
      (by norm_num) (by positivity)
  have hmpi0 : 0 ≤ mpi := le_trans (by norm_num) hmpi.1
  have hf0 : 0 ≤ f := le_trans (by norm_num) hf.1
  have hhi : mpi ^ 2 * f ^ 2 * (z / (1 + z) ^ 2) ≤ (135.1 : ℝ) ^ 2 * 93 ^ 2 * 0.232 :=
    mul_le_mul (mul_le_mul (pow_le_pow_left₀ hmpi0 hmpi.2 2) (pow_le_pow_left₀ hf0 hf.2 2)
      (sq_nonneg f) (by norm_num)) hw.2 (by positivity) (by norm_num)
  rw [← h] at hlo hhi
  constructor
  · refine lt_sqrt_of_sq_lt (lt_of_mul_lt_mul_right (lt_of_lt_of_le ?_ hlo) (by positivity))
    norm_num
  · rw [sqrt_lt' (by norm_num)]
    refine lt_of_mul_lt_mul_right (lt_of_le_of_lt hhi ?_) (by positivity : (0 : ℝ) ≤ (10 ^ 15) ^ 2)
    norm_num

end PhysicsMath.ParticlePhysics.Axions
