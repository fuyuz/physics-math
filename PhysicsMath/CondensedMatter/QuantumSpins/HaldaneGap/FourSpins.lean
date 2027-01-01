module

public import PhysicsMath.CondensedMatter.QuantumSpins.HaldaneGap.Bond
public import PhysicsMath.CondensedMatter.QuantumSpins.HaldaneGap.SpinSectors

/-!
# The gap of the AKLT chain of four spins

For the open chain of four spins `1`, `h = P₂(0,1) + P₂(1,2) + P₂(2,3)` satisfies
`h² ≥ (4/9) h`: it has no eigenvalue between `0` and `4/9` (the smallest nonzero one is `0.4489…`).
By the rotation invariance it is enough to check this on the 19 states with `S^z = 0`. There
`108 (h² - (4/9) h)` is an integer matrix, and it is written as a sum of `17` squares of integer
vectors with positive weights; the kernel checks this identity of integer matrices.

## Physical assumptions
None beyond the postulates of quantum mechanics; the Hamiltonian describes the system.

## Main definitions
- `akltFourSpins`: the Hamiltonian of the open chain of four spins

## Main results
- `posSemidef_akltFourSpins`: `h² ≥ (4/9) h`

## References
- S. Knabe, *Energy gaps and elementary excitations for certain VBS-quantum antiferromagnets*, J.
  Stat. Phys. 52, 627 (1988)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.QuantumSpins

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.Mathematics

/-- The Hamiltonian of the open AKLT chain of four spins `1`. -/
noncomputable def akltFourSpins : SpinOp (Fin 4) 2 :=
  ∑ x : Fin 3, akltBond x.castSucc x.succ

/-- Six times the matrix elements of `akltFourSpins`. -/
private def fourK (σ τ : Fin 4 → Fin 3) : ℤ :=
  ∑ x : Fin 3, if (∀ z, z ≠ x.castSucc → z ≠ x.succ → σ z = τ z) then
    akltPair (σ x.castSucc) (σ x.succ) (τ x.castSucc) (τ x.succ) else 0

private theorem akltFourSpins_apply (σ τ : Fin 4 → Fin 3) :
    akltFourSpins σ τ = 6⁻¹ * (fourK σ τ : ℂ) := by
  rw [akltFourSpins, Matrix.sum_apply, fourK, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [akltBond_apply Fin.castSucc_lt_succ.ne, Int.cast_ite, mul_ite, Int.cast_zero, mul_zero]
  split_ifs <;> ring

/-- The bonds preserve the sum of the indices, that is the total `S^z`. -/
private theorem sum_eq_of_fourK_ne_zero {σ τ : Fin 4 → Fin 3} (h : fourK σ τ ≠ 0) :
    ∑ z, (σ z : ℕ) = ∑ z, (τ z : ℕ) := by
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [ite_ne_right_iff] at hx
  obtain ⟨hout, hpair⟩ := hx
  rw [akltPair, ite_ne_right_iff] at hpair
  have hxy : x.castSucc ≠ x.succ := Fin.castSucc_lt_succ.ne
  have hsplit : ∀ f : Fin 4 → ℕ,
      ∑ z, f z = f x.castSucc + f x.succ + ∑ z ∈ {x.castSucc, x.succ}ᶜ, f z := fun f => by
    rw [← sum_pair hxy, sum_add_sum_compl]
  rw [hsplit, hsplit fun z => (τ z : ℕ), hpair.1]
  congr 1
  refine sum_congr rfl fun z hz => ?_
  rw [mem_compl, mem_insert, mem_singleton, not_or] at hz
  rw [hout z hz.1 hz.2]

/-! ### The certificate in the sector `S^z = 0` -/

/-- The configurations of four spins with `S^z = 0`. -/
private def sector : Fin 19 → Fin 4 → Fin 3 :=
  ![![0, 0, 2, 2], ![0, 1, 1, 2], ![0, 1, 2, 1], ![0, 2, 0, 2], ![0, 2, 1, 1], ![0, 2, 2, 0],
    ![1, 0, 1, 2], ![1, 0, 2, 1], ![1, 1, 0, 2], ![1, 1, 1, 1], ![1, 1, 2, 0], ![1, 2, 0, 1],
    ![1, 2, 1, 0], ![2, 0, 0, 2], ![2, 0, 1, 1], ![2, 0, 2, 0], ![2, 1, 0, 1], ![2, 1, 1, 0],
    ![2, 2, 0, 0]]

/-- Six times `h` in this sector. -/
private def sectorK : Matrix (Fin 19) (Fin 19) ℤ :=
  Matrix.of ![![13, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 10, 3, 2, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 3, 9, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 2, 0, 3, 2, 1, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 3, 2, 8, 2, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 2, 8, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 3, 0, 0, 0, 0, 9, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 3, 0, 0, 0, 3, 7, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 2, 0, 0, 3, 0, 8, 2, 1, 0, 0, 2, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 2, 0, 0, 2, 2, 12, 2, 2, 0, 0, 2, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 2, 0, 0, 1, 2, 8, 0, 3, 0, 0, 2, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 7, 3, 0, 0, 0, 3, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 9, 0, 0, 0, 0, 3, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 8, 2, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 2, 8, 2, 3, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 1, 2, 3, 0, 2, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 3, 0, 9, 3, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 2, 3, 10, 2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 13]]

/-- The weights of the certificate. -/
private def certWeight : Fin 17 → ℤ :=
  ![24875299555168832631706176640, 85776895017823560798986816, 28312667059672813466658240,
    16252805303611777676160, 3280962953366318981376, 256240232564186047636800,
    563544393840760081769439647040, 30528776726798112775275762240, 80128022904981923294687040,
    11352538285177838892391259827200, 30528776726798112775275762240,
    17096114967006943154154426854400, 31982527999502784812193655680,
    26511832420640466357476319840, 51979092988582381182705, 285465072624907547644335,
    725213839553162301999604008600]

/-- The vectors of the certificate. -/
private def certVector : Fin 17 → Fin 19 → ℤ :=
  ![![26, 34, 18, 27, 34, 37, 18, 0, 34, 24, 34, 0, 18, 37, 34, 27, 18, 34, 26],
    ![-104, -136, 90, 0, 359, -40, 90, 468, 359, 1740, 359, 468, 90, -40, 359, 0, 90, -136, -104],
    ![-138, 1013, 1227, 0, 149, -294, 1227, 1143, 149, 0, 149, 1143, 1227, -294, 149, 0, 1227,
      1013, -138],
    ![-42787, -35255, 0, 0, 7470, 33679, 0, 20315, 7470, 0, 7470, 20315, 0, 33679, 7470, 0, 0,
      -35255, -42787],
    ![167757, -1412, 0, 0, -19977, 0, 0, 41366, -19977, 0, -19977, 41366, 0, 0, -19977, 0, 0,
      -1412, 167757],
    ![0, -8814, 0, 0, 5117, 0, 0, -1420, 5117, 0, 5117, -1420, 0, 0, 5117, 0, 0, -8814, 0],
    ![0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 33, 0, 20, 6, -33, 0, -20, 0, 20, 0, 33, -6, -20, 0, -33, 0, 0],
    ![0, 0, 0, 0, 381, 694, 0, 0, -381, 0, 381, 0, 0, -694, -381, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
    ![0, 0, 33, 0, 23, 0, -33, 0, -23, 0, -23, 0, -33, 0, 23, 0, 33, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0],
    ![26, 34, 18, 21, 22, 0, 18, 0, 22, 0, -22, 0, -18, 0, -22, -21, -18, -34, -26],
    ![0, 18, 37, 0, 9, 0, 37, 38, 9, 0, -9, -38, -37, 0, -9, 0, -37, -18, 0],
    ![8740, 32384, 7209, 0, -8983, 0, 7209, 0, -8983, 0, 8983, 0, -7209, 0, 8983, 0, -7209,
      -32384, -8740],
    ![20052, 0, -2131, 0, -2131, 0, -2131, 0, -2131, 0, 2131, 0, 2131, 0, 2131, 0, 2131, 0,
      -20052],
    ![0, 0, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 0]]

/-- The common factor of the certificate. -/
private def certScale : ℤ := 671633087989558481056066769280

private theorem fourK_sector :
    (Matrix.of fun i j => fourK (sector i) (sector j)) = sectorK := by
  decide +kernel

private theorem sector_injective : Function.Injective sector := by
  decide +kernel

private theorem mem_range_sector : ∀ σ : Fin 4 → Fin 3, ∑ z, (σ z : ℕ) = 4 → ∃ i, sector i = σ := by
  decide +kernel

/-- `108 (h² - (4/9) h) = 3 (6h)² - 8 (6h)` is a sum of squares with positive weights. -/
private theorem sector_certificate :
    certScale • ((3 : ℤ) • (sectorK * sectorK) - (8 : ℤ) • sectorK)
      = Matrix.of fun i j => ∑ k, certWeight k * (certVector k i * certVector k j) := by
  decide +kernel

private theorem certWeight_nonneg : ∀ k, 0 ≤ certWeight k := by
  decide +kernel

/-! ### The gap -/

/-- `h² - (4/9) h` is nonnegative on the states with `S^z = 0`. -/
private theorem posSemidef_sector :
    ((akltFourSpins * akltFourSpins - (4 / 9 : ℂ) • akltFourSpins).submatrix sector
      sector).PosSemidef := by
  have hsum : (akltFourSpins * akltFourSpins - (4 / 9 : ℂ) • akltFourSpins).submatrix sector sector
      = ((108 * certScale : ℝ)⁻¹ : ℝ) • ∑ k, (certWeight k : ℝ) •
          vecMulVec (fun i => (certVector k i : ℂ)) (star fun i => (certVector k i : ℂ)) := by
    have hh : ∀ i j, akltFourSpins (sector i) (sector j) = 6⁻¹ * (sectorK i j : ℂ) := fun i j => by
      rw [akltFourSpins_apply, ← fourK_sector, of_apply]
    have hsq : ∀ i j, (akltFourSpins * akltFourSpins) (sector i) (sector j)
        = 36⁻¹ * ((sectorK * sectorK) i j : ℂ) := by
      intro i j
      have h1 : (akltFourSpins * akltFourSpins) (sector i) (sector j)
          = ∑ l, akltFourSpins (sector i) (sector l) * akltFourSpins (sector l) (sector j) := by
        rw [Matrix.mul_apply]
        refine (Fintype.sum_of_injective sector sector_injective _ _ (fun ρ hρ => ?_)
          fun _ => rfl).symm
        by_contra h
        have h2 : fourK (sector i) ρ ≠ 0 := fun h0 =>
          h (by rw [akltFourSpins_apply (sector i), h0, Int.cast_zero, mul_zero, zero_mul])
        refine hρ (mem_range_sector ρ ?_)
        rw [← sum_eq_of_fourK_ne_zero h2]
        exact (by decide +kernel : ∀ i, ∑ z, ((sector i z : Fin 3) : ℕ) = 4) i
      rw [h1, Matrix.mul_apply, Int.cast_sum, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [hh, hh, Int.cast_mul]
      ring
    ext i j
    have hc : (certScale : ℂ) ≠ 0 := Int.cast_ne_zero.2 (by decide)
    have hcert := congrArg (Int.cast : ℤ → ℂ) (congrFun (congrFun sector_certificate i) j)
    simp only [Matrix.smul_apply, Matrix.sub_apply, of_apply, smul_eq_mul, Int.cast_mul,
      Int.cast_sub, Int.cast_sum, Int.cast_ofNat] at hcert
    rw [submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, hsq, hh, Matrix.smul_apply,
      Matrix.sum_apply]
    simp only [Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, star_intCast, Complex.real_smul]
    push_cast
    rw [← hcert, smul_eq_mul]
    field_simp
    ring
  rw [hsum]
  refine (posSemidef_sum univ fun k _ => ?_).smul (inv_nonneg.2 (mul_nonneg (by norm_num)
    (Int.cast_nonneg (by decide))))
  exact (posSemidef_vecMulVec_self_star _).smul (Int.cast_nonneg (certWeight_nonneg k))

/-- **The gap of four spins**: `h² ≥ (4/9) h` for the open AKLT chain of four spins `1`. -/
theorem posSemidef_akltFourSpins :
    (akltFourSpins * akltFourSpins - (4 / 9 : ℂ) • akltFourSpins).PosSemidef := by
  have hH : akltFourSpins.IsHermitian := by
    rw [akltFourSpins, Matrix.IsHermitian, conjTranspose_sum]
    exact sum_congr rfl fun x _ => (isHermitian_akltBond _ _).eq
  have hcomm : ∀ a, Commute (totalSpin 2 univ a) akltFourSpins := by
    intro a
    refine Commute.sum_right _ _ _ fun x _ => ?_
    have h := totalSpin_commute_spinDot (Λ := Fin 4) 2 a x.castSucc x.succ
    rw [akltBond_eq]
    exact (((h.mul_right h).add_right (h.smul_right _)).add_right
      ((Commute.one_right _).smul_right _)).smul_right _
  have h49 : IsSelfAdjoint (4 / 9 : ℂ) := by
    rw [IsSelfAdjoint, star_div₀, star_ofNat, star_ofNat]
  refine posSemidef_of_quadForm_sector_zero_nonneg (K := 4) rfl ?_
    (fun a => ((hcomm a).mul_right (hcomm a)).sub_right ((hcomm a).smul_right _)) fun v hv => ?_
  · refine IsHermitian.sub ?_ (hH.smul h49)
    rw [Matrix.IsHermitian, conjTranspose_mul, hH.eq]
  · have h0 : ∀ σ, σ ∉ Set.range sector → v σ = 0 := fun σ hσ =>
      hv σ fun h => hσ (mem_range_sector σ h)
    refine le_of_le_of_eq (posSemidef_sector.re_dotProduct_nonneg (v ∘ sector)) ?_
    refine congrArg Complex.re ?_
    set M := akltFourSpins * akltFourSpins - (4 / 9 : ℂ) • akltFourSpins with hM'
    have h1 : ∀ i, (M.submatrix sector sector *ᵥ (v ∘ sector)) i = (M *ᵥ v) (sector i) :=
      fun i => Fintype.sum_of_injective sector sector_injective
        (fun j => M (sector i) (sector j) * v (sector j)) (fun τ => M (sector i) τ * v τ)
        (fun τ hτ => by rw [h0 τ hτ, mul_zero]) fun _ => rfl
    exact Fintype.sum_of_injective sector sector_injective
      (fun i => star (v (sector i)) * (M.submatrix sector sector *ᵥ (v ∘ sector)) i)
      (fun σ => star (v σ) * (M *ᵥ v) σ) (fun σ hσ => by rw [h0 σ hσ, star_zero, zero_mul])
      fun i => by rw [h1]

end PhysicsMath.CondensedMatter.QuantumSpins
