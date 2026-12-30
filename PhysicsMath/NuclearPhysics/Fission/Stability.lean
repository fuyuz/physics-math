module

public import PhysicsMath.Mathematics.EllipsoidMeans
public import PhysicsMath.NuclearPhysics.Fission.ChargedDrop
public import PhysicsMath.NuclearPhysics.LiquidDrop

/-!
# The stability of a charged drop against fission

A charged drop is deformed from a sphere into the ellipsoid `exp(H)(B)`, `H` symmetric without
trace. Up to terms of third order in `H` the Coulomb energy is `E_C (1 - (2/15) tr H²)` and the
surface energy `E_S (1 + (4/15) tr H²)`, so the energy changes by `(4/15) E_S (1 - x) tr H²` with
the **fissility** `x = E_C/(2E_S)`: the spherical drop is a strict local minimum among the
ellipsoids of its volume for `x < 1` and not a minimum for `x > 1` (Bohr and Wheeler). With the
mass formula `x = (a_c/2a_s) Z²/A`, and the limit is `Z²/A ≈ 50`, while a division into halves
releases energy already for `Z²/A > 17.6`.

## Physical assumptions
- **Input that describes a model**: the charged incompressible drop with surface tension of
  `ChargedDrop.lean`; for the last part the mass formula of `LiquidDrop.lean`.

## Main definitions
- `ChargedDrop.fissility`, `LiquidDrop.chargedDrop`

## Main results
- `ChargedDrop.abs_coulomb_exp_sub_le`, `ChargedDrop.abs_surface_exp_sub_le`,
  `ChargedDrop.abs_energy_exp_sub_le`
- `ChargedDrop.exists_energy_one_lt`: a strict local minimum for `x < 1`
- `ChargedDrop.exists_energy_exp_lt_one`: not a minimum for `x > 1`
- `LiquidDrop.barrier`: between `Z²/A = 18` and `50` fission releases energy, but the spherical
  nucleus is a local minimum

## Not covered
Deformations other than ellipsoids, the height of the barrier and the point of saddle,
tunnelling through the barrier, and shell effects, which deform some nuclei in their ground state.

## References
- N. Bohr, J. A. Wheeler, *The Mechanism of Nuclear Fission*, Phys. Rev. **56**, 426 (1939),
  doi 10.1103/PhysRev.56.426
-/

@[expose] public section

open Real Matrix NormedSpace PhysicsMath.Mathematics
open scoped Matrix

namespace PhysicsMath.NuclearPhysics

namespace ChargedDrop

variable (D : ChargedDrop) {H P : Matrix (Fin 3) (Fin 3) ℝ}

/-- The **fissility** `x = E_C/(2E_S)` of a charged drop. -/
noncomputable def fissility : ℝ :=
  D.sphereCoulomb / (2 * D.sphereSurface)

private theorem abs_det_exp (hH : H.IsSymm) (htr : H.trace = 0) : |(exp H).det| = 1 := by
  rw [det_exp_of_isSymm hH htr, abs_one]

/-- **The Coulomb energy of a slightly deformed drop** is `E_C (1 - (2/15) tr H²)`. -/
theorem abs_coulomb_exp_sub_le (hH : H.IsSymm) (htr : H.trace = 0)
    (hs : frobeniusSq H ≤ 1 / 64) :
    |D.coulomb (exp H) - D.sphereCoulomb * (1 - 2 / 15 * frobeniusSq H)|
      ≤ D.sphereCoulomb * (90 * √(frobeniusSq H) ^ 3) := by
  rw [D.coulomb_eq (abs_det_exp hH htr), ← mul_sub, abs_mul, abs_of_pos D.sphereCoulomb_pos]
  exact mul_le_mul_of_nonneg_left (inverseMean_exp_sub_le hH htr hs) D.sphereCoulomb_pos.le

/-- **The surface energy of a slightly deformed drop** is `E_S (1 + (4/15) tr H²)`. -/
theorem abs_surface_exp_sub_le (hH : H.IsSymm) (htr : H.trace = 0)
    (hs : frobeniusSq H ≤ 1 / 64) :
    |D.surface (exp H) - D.sphereSurface * (1 + 4 / 15 * frobeniusSq H)|
      ≤ D.sphereSurface * (90 * √(frobeniusSq H) ^ 3) := by
  rw [D.surface_eq (abs_det_exp hH htr), ← mul_sub, abs_mul, abs_of_pos D.sphereSurface_pos]
  exact mul_le_mul_of_nonneg_left (areaMean_exp_sub_le hH htr hs) D.sphereSurface_pos.le

/-- **The energy of deformation** is `(4/15) E_S (1 - x) tr H²` up to third order. -/
theorem abs_energy_exp_sub_le (hH : H.IsSymm) (htr : H.trace = 0)
    (hs : frobeniusSq H ≤ 1 / 64) :
    |D.energy (exp H) - D.energy 1 - 4 / 15 * D.sphereSurface * (1 - D.fissility)
        * frobeniusSq H|
      ≤ 90 * (D.sphereSurface + D.sphereCoulomb) * √(frobeniusSq H) ^ 3 := by
  have h1 := D.abs_surface_exp_sub_le hH htr hs
  have h2 := D.abs_coulomb_exp_sub_le hH htr hs
  have e : D.energy (exp H) - D.energy 1 - 4 / 15 * D.sphereSurface * (1 - D.fissility)
        * frobeniusSq H
      = (D.surface (exp H) - D.sphereSurface * (1 + 4 / 15 * frobeniusSq H))
        + (D.coulomb (exp H) - D.sphereCoulomb * (1 - 2 / 15 * frobeniusSq H)) := by
    have := D.sphereSurface_pos.ne'
    rw [D.energy_one, energy, fissility]
    field_simp
    ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

/-- The bound of third order is smaller than the term of second order. -/
private theorem exists_third_order_lt {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 / 64 ∧ ∀ q, 0 < q → q < δ → K * √q ^ 3 < c * q := by
  refine ⟨min (1 / 64) ((c / K) ^ 2), lt_min (by norm_num) (by positivity), min_le_left _ _,
    fun q hq hqδ => ?_⟩
  have h1 : √q < c / K := by
    rw [sqrt_lt' (by positivity)]
    exact hqδ.trans_le (min_le_right _ _)
  have h2 : K * √q < c := by
    rw [lt_div_iff₀ hK] at h1
    linarith
  have e : K * √q ^ 3 = (K * √q) * q := by
    rw [pow_succ, sq_sqrt hq.le]
    ring
  rw [e]
  exact mul_lt_mul_of_pos_right h2 hq

private theorem frobeniusSq_pos (h : H ≠ 0) : 0 < frobeniusSq H :=
  (frobeniusSq_nonneg H).lt_of_ne fun e => h (frobeniusSq_eq_zero.1 e.symm)

private theorem exists_energy_exp (hx : D.fissility < 1) :
    ∃ δ, 0 < δ ∧ ∀ H : Matrix (Fin 3) (Fin 3) ℝ, H.IsSymm → H.trace = 0 → H ≠ 0 →
      frobeniusSq H < δ → D.energy 1 < D.energy (exp H) := by
  have hS := D.sphereSurface_pos
  have hC := D.sphereCoulomb_pos
  have hc : 0 < 4 / 15 * D.sphereSurface * (1 - D.fissility) :=
    mul_pos (by positivity) (sub_pos.2 hx)
  obtain ⟨δ, hδ, h64, h⟩ := exists_third_order_lt hc
    (show 0 < 90 * (D.sphereSurface + D.sphereCoulomb) by positivity)
  refine ⟨δ, hδ, fun H hH htr h0 hlt => ?_⟩
  have h1 := (abs_le.1 (D.abs_energy_exp_sub_le hH htr (hlt.le.trans h64))).1
  have h2 := h _ (frobeniusSq_pos h0) hlt
  linarith

/-- **A drop with `x < 1` is stable**: the sphere has strictly less energy than all other
ellipsoids `P(B)` of the same volume near it, `P` positive definite with `det P = 1`. -/
theorem exists_energy_one_lt (hx : D.fissility < 1) :
    ∃ δ, 0 < δ ∧ ∀ P : Matrix (Fin 3) (Fin 3) ℝ, P.PosDef → P.det = 1 → P ≠ 1 →
      frobeniusSq (P - 1) < δ → D.energy 1 < D.energy P := by
  obtain ⟨δ, hδ, h⟩ := D.exists_energy_exp hx
  refine ⟨min (1 / 4) (δ / 4), lt_min (by norm_num) (by positivity), fun P hP hdet h1 hlt => ?_⟩
  obtain ⟨H, hH, htr, rfl, hsmall⟩ := exists_exp_eq_of_posDef hP hdet
  have h4 := hsmall (hlt.le.trans (min_le_left _ _))
  refine h H hH htr (fun h0 => h1 (by rw [h0, NormedSpace.exp_zero])) ?_
  have := hlt.trans_le (min_le_right _ _)
  linarith

/-- **A drop with `x > 1` is unstable**: arbitrarily close to the sphere there are ellipsoids of
the same volume with less energy. -/
theorem exists_energy_exp_lt_one (hx : 1 < D.fissility) {δ : ℝ} (hδ : 0 < δ) :
    ∃ H : Matrix (Fin 3) (Fin 3) ℝ, H.IsSymm ∧ H.trace = 0 ∧ H ≠ 0 ∧ frobeniusSq H < δ ∧
      (exp H).det = 1 ∧ D.energy (exp H) < D.energy 1 := by
  have hS := D.sphereSurface_pos
  have hC := D.sphereCoulomb_pos
  have hc : 0 < 4 / 15 * D.sphereSurface * (D.fissility - 1) :=
    mul_pos (by positivity) (sub_pos.2 hx)
  obtain ⟨ε, hε, h64, h⟩ := exists_third_order_lt hc
    (show 0 < 90 * (D.sphereSurface + D.sphereCoulomb) by positivity)
  set t := √(min δ ε) / 2 with ht
  have hm : 0 < min δ ε := lt_min hδ hε
  have ht0 : 0 < t := by positivity
  set H : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![t, -t, 0] with hHd
  have hH : H.IsSymm := isSymm_diagonal _
  have htr : H.trace = 0 := by simp [hHd, trace_diagonal, Fin.sum_univ_three]
  have hq : frobeniusSq H = min δ ε / 2 := by
    have e : frobeniusSq H = 2 * t ^ 2 := by
      simp [hHd, frobeniusSq, Fin.sum_univ_three, diagonal_apply]
      ring
    rw [e, ht, div_pow, sq_sqrt hm.le]
    ring
  have hqε : frobeniusSq H < ε := by
    have := min_le_right δ ε
    linarith
  have h0 : H ≠ 0 := by
    intro e
    rw [e] at hq
    simp [frobeniusSq] at hq
    linarith
  refine ⟨H, hH, htr, h0, ?_, det_exp_of_isSymm hH htr, ?_⟩
  · have := min_le_left δ ε
    linarith
  · have h1 := (abs_le.1 (D.abs_energy_exp_sub_le hH htr (hqε.le.trans h64))).2
    have h2 := h _ (frobeniusSq_pos h0) hqε
    linarith

end ChargedDrop

namespace LiquidDrop

variable (d : LiquidDrop) {A Z : ℝ}

/-- The charged drop with the surface energy `a_s A^{2/3}` and the Coulomb energy
`a_c Z²/A^{1/3}` of the mass formula, in the unit of length of its radius. -/
noncomputable def chargedDrop (A Z : ℝ) (hA : 0 < A) (hZ : Z ≠ 0) : ChargedDrop where
  radius := 1
  charge := √(20 * π / 3 * (d.coulomb * Z ^ 2 / A ^ (1 / 3 : ℝ)))
  tension := d.surface * A ^ (2 / 3 : ℝ) / (4 * π)
  radius_pos := one_pos
  charge_ne_zero := by
    have h1 := d.coulomb_pos
    have h2 : 0 < A ^ (1 / 3 : ℝ) := rpow_pos_of_pos hA _
    have h3 : 0 < Z ^ 2 := by positivity
    exact (sqrt_pos.2 (by positivity)).ne'
  tension_pos := by
    have h1 := d.surface_pos
    have h2 : 0 < A ^ (2 / 3 : ℝ) := rpow_pos_of_pos hA _
    positivity

theorem sphereSurface_chargedDrop (hA : 0 < A) (hZ : Z ≠ 0) :
    (d.chargedDrop A Z hA hZ).sphereSurface = d.surface * A ^ (2 / 3 : ℝ) := by
  have := pi_ne_zero
  simp only [chargedDrop, ChargedDrop.sphereSurface]
  field_simp

theorem sphereCoulomb_chargedDrop (hA : 0 < A) (hZ : Z ≠ 0) :
    (d.chargedDrop A Z hA hZ).sphereCoulomb = d.coulomb * Z ^ 2 / A ^ (1 / 3 : ℝ) := by
  have h1 := d.coulomb_pos
  have h2 : 0 < A ^ (1 / 3 : ℝ) := rpow_pos_of_pos hA _
  have := pi_ne_zero
  simp only [chargedDrop, ChargedDrop.sphereCoulomb]
  rw [sq_sqrt (by positivity)]
  field_simp
  ring

/-- **The fissility of a nucleus** is `(a_c/2a_s) Z²/A`. -/
theorem fissility_chargedDrop (hA : 0 < A) (hZ : Z ≠ 0) :
    (d.chargedDrop A Z hA hZ).fissility = d.coulomb / (2 * d.surface) * (Z ^ 2 / A) := by
  have h1 := d.surface_pos
  have h2 : 0 < A ^ (1 / 3 : ℝ) := rpow_pos_of_pos hA _
  have e1 : A ^ (2 / 3 : ℝ) = A ^ (1 / 3 : ℝ) * A ^ (1 / 3 : ℝ) := by
    rw [← rpow_add hA]
    norm_num
  have e2 : A = A ^ (1 / 3 : ℝ) * A ^ (1 / 3 : ℝ) * A ^ (1 / 3 : ℝ) := by
    rw [← rpow_add hA, ← rpow_add hA]
    norm_num
  rw [ChargedDrop.fissility, d.sphereCoulomb_chargedDrop, d.sphereSurface_chargedDrop, e1]
  set t := A ^ (1 / 3 : ℝ)
  rw [e2]
  field_simp

/-- **The barrier against fission**: with the measured coefficients and `18 ≤ Z²/A ≤ 50` a
division into halves releases energy, but every small deformation into an ellipsoid of the same
volume costs energy. -/
theorem barrier (hA : 0 < A) (hZ : Z ≠ 0) (h18 : 18 ≤ Z ^ 2 / A) (h50 : Z ^ 2 / A ≤ 50) :
    measured.binding A Z < 2 * measured.binding (A / 2) (Z / 2) ∧
      ∃ δ, 0 < δ ∧ ∀ P : Matrix (Fin 3) (Fin 3) ℝ, P.PosDef → P.det = 1 → P ≠ 1 →
        frobeniusSq (P - 1) < δ →
          (measured.chargedDrop A Z hA hZ).energy 1
            < (measured.chargedDrop A Z hA hZ).energy P := by
  refine ⟨(measured.fission_iff hA Z).2 (lt_of_lt_of_le ?_ h18),
    ChargedDrop.exists_energy_one_lt _ ?_⟩
  · set w := (2 : ℝ) ^ (1 / 3 : ℝ) with hw
    have w0 : 0 < w := rpow_pos_of_pos two_pos _
    have w3 : w ^ 3 = 2 := by
      rw [hw, ← rpow_natCast, ← rpow_mul zero_le_two]
      norm_num
    have wlt : w < 1.264 :=
      lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [w3]; norm_num)
    have h3 : (2 : ℝ) ^ (-(2 / 3) : ℝ) = w / 2 := by
      have : (-(2 / 3) : ℝ) = 1 / 3 - 1 := by norm_num
      rw [this, rpow_sub two_pos, rpow_one, ← hw]
    have den : 0 < 1 - w / 2 := by linarith [show w < 2 by linarith]
    rw [h3]
    simp only [measured]
    rw [← mul_div_assoc, div_lt_iff₀ den]
    norm_num at wlt ⊢
    linarith
  · rw [measured.fissility_chargedDrop]
    simp only [measured]
    norm_num at h50 ⊢
    linarith

end LiquidDrop

end PhysicsMath.NuclearPhysics
