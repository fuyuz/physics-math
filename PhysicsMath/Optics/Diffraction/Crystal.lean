module

public import Mathlib.Probability.Independence.Integration
public import PhysicsMath.Optics.Diffraction.PointSources
public import PhysicsMath.Optics.Interference.Grating

/-!
# Diffraction by a crystal: Laue, Bragg, extinctions, Debye and Waller

Scatterers at `r_j` in a plane wave `e^{ik_in·x}` radiate far away in the direction `s` with the
amplitude `∑ e^{-iQ·r_j}`, `Q = k s - k_in`. For a lattice this is a product of three gratings.

## Physical assumptions
Those of `PointSources.lean`. Every scatterer is hit by the incident wave only and scatters once,
equally and in all directions (the kinematical theory); this describes the system. The lattice is
rigid, or its points are displaced by given random vectors.

## Main results
- `tendsto_farField_scatterers`: the pattern far away is `crystalSum`
- `normSq_crystalSum_lattice`: `∏ sin²(N_i Q·a_i/2)/sin²(Q·a_i/2)`
- `normSq_crystalSum_lattice_eq_iff`: **Laue's conditions** `Q·a_i ∈ 2πℤ`
- `bragg_iff`: **Bragg's law** `2d sin θ = nλ`
- `structureFactor_bcc_eq_zero_iff`, `structureFactor_fcc_eq_zero_iff`,
  `structureFactor_diamond_eq_zero_iff`: **the extinctions**
- `integral_normSq_crystalSum_displaced`: **Debye and Waller**

## Not covered
Multiple scattering (the dynamical theory), absorption, and the distribution of the thermal
displacements.

## References
- W. H. Bragg, W. L. Bragg, *The reflection of X-rays by crystals*,
  Proc. R. Soc. Lond. A 88, 428 (1913)
- I. Waller, *Zur Frage der Einwirkung der Wärmebewegung auf die Interferenz von
  Röntgenstrahlen*, Z. Phys. 17, 398 (1923)
- M. Born, E. Wolf, *Principles of Optics*
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.Optics.Interference MeasureTheory
  ProbabilityTheory Filter Finset
open scoped Topology Real Matrix ComplexConjugate

namespace PhysicsMath.Optics.Diffraction

variable {β γ : Type*} [Fintype β] [Fintype γ]

/-- The amplitude `∑ e^{-iQ·r_j}` of scatterers at `r_j` for the momentum transfer `Q`. -/
noncomputable def crystalSum (r : β → Fin 3 → ℝ) (Q : Fin 3 → ℝ) : ℂ :=
  ∑ j, exp (-(I * (Q ⬝ᵥ r j : ℝ)))

/-- **Scatterers in a plane wave**: sources at `r_j` with the amplitudes `e^{ik_in·r_j}` of the
incident wave have far away the amplitude `∑ e^{-iQ·r_j}` with `Q = k s - k_in`. -/
theorem tendsto_farField_scatterers (k : ℝ) (kin : Fin 3 → ℝ) (r : β → Fin 3 → ℝ)
    {s : Fin 3 → ℝ} (hs : radius s = 1) :
    Tendsto (fun R : ℝ => R * exp (-(I * k * R))
        * pointSources k r (fun j => exp (I * (kin ⬝ᵥ r j : ℝ))) (R • s)) atTop
      (𝓝 (crystalSum r (k • s - kin))) := by
  have h : crystalSum r (k • s - kin)
      = sourcesAmplitude k r (fun j => exp (I * (kin ⬝ᵥ r j : ℝ))) s := by
    refine sum_congr rfl fun j _ => ?_
    rw [← exp_add, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    push_cast
    ring_nf
  rw [h]
  exact tendsto_farField_pointSources k r _ hs

/-! ### Lattice and basis -/

/-- **Lattice with a basis**: the sum factorizes. -/
theorem crystalSum_add (r : β → Fin 3 → ℝ) (b : γ → Fin 3 → ℝ) (Q : Fin 3 → ℝ) :
    crystalSum (fun p : β × γ => r p.1 + b p.2) Q = crystalSum r Q * crystalSum b Q := by
  rw [crystalSum, crystalSum, crystalSum, sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← exp_add, dotProduct_add]
  push_cast
  ring_nf

/-- The lattice point `n₁a₁ + n₂a₂ + n₃a₃` with `0 ≤ n_i < N_i`. -/
def latticePoint (a : Fin 3 → Fin 3 → ℝ) {N : Fin 3 → ℕ} (n : ∀ i, Fin (N i)) : Fin 3 → ℝ :=
  ∑ i, ((n i : ℕ) : ℝ) • a i

/-- The sum over a lattice is the product of the sums of three gratings. -/
theorem crystalSum_lattice (a : Fin 3 → Fin 3 → ℝ) (N : Fin 3 → ℕ) (Q : Fin 3 → ℝ) :
    crystalSum (latticePoint a (N := N)) Q = ∏ i, gratingSum (N i) (-(Q ⬝ᵥ a i)) := by
  have h : ∀ i, gratingSum (N i) (-(Q ⬝ᵥ a i))
      = ∑ n : Fin (N i), exp (-(I * ((n : ℕ) * (Q ⬝ᵥ a i) : ℝ))) := by
    intro i
    rw [gratingSum, ← Fin.sum_univ_eq_sum_range fun n : ℕ =>
      exp (I * (n * -(Q ⬝ᵥ a i) : ℝ))]
    refine sum_congr rfl fun n _ => ?_
    push_cast
    ring_nf
  simp only [h]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [← exp_sum, latticePoint, dotProduct_sum]
  congr 1
  rw [sum_neg_distrib, ← mul_sum, ofReal_sum]
  simp only [dotProduct_smul, smul_eq_mul]

private theorem normSq_gratingSum_neg (N : ℕ) (δ : ℝ) :
    normSq (gratingSum N (-δ)) = normSq (gratingSum N δ) := by
  have h : gratingSum N (-δ) = conj (gratingSum N δ) := by
    rw [gratingSum, gratingSum, map_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [← exp_conj, map_mul, conj_I, conj_ofReal]
    push_cast
    ring_nf
  rw [h, normSq_conj]

/-- The intensity of a lattice is the product of the intensities of three gratings. -/
theorem normSq_crystalSum_lattice_eq_prod (a : Fin 3 → Fin 3 → ℝ) (N : Fin 3 → ℕ)
    (Q : Fin 3 → ℝ) :
    normSq (crystalSum (latticePoint a (N := N)) Q)
      = ∏ i, normSq (gratingSum (N i) (Q ⬝ᵥ a i)) := by
  rw [crystalSum_lattice, map_prod]
  simp only [normSq_gratingSum_neg]

/-- **The intensity of a lattice**: `∏ sin²(N_i Q·a_i/2)/sin²(Q·a_i/2)`. -/
theorem normSq_crystalSum_lattice (a : Fin 3 → Fin 3 → ℝ) (N : Fin 3 → ℕ) {Q : Fin 3 → ℝ}
    (h : ∀ i, Real.sin (Q ⬝ᵥ a i / 2) ≠ 0) :
    normSq (crystalSum (latticePoint a (N := N)) Q)
      = ∏ i, Real.sin (N i * (Q ⬝ᵥ a i) / 2) ^ 2 / Real.sin (Q ⬝ᵥ a i / 2) ^ 2 := by
  rw [normSq_crystalSum_lattice_eq_prod]
  exact prod_congr rfl fun i _ => normSq_gratingSum (N i) (h i)

private theorem normSq_gratingSum_le_sq (N : ℕ) (δ : ℝ) :
    normSq (gratingSum N δ) ≤ (N : ℝ) ^ 2 := by
  rw [normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_gratingSum_le N δ) 2

/-- The intensity of a lattice is at most the square of the number of its points. -/
theorem normSq_crystalSum_lattice_le (a : Fin 3 → Fin 3 → ℝ) (N : Fin 3 → ℕ) (Q : Fin 3 → ℝ) :
    normSq (crystalSum (latticePoint a (N := N)) Q) ≤ ∏ i, (N i : ℝ) ^ 2 := by
  rw [normSq_crystalSum_lattice_eq_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => normSq_nonneg _)
    fun i _ => normSq_gratingSum_le_sq _ _

/-- **Laue's conditions**: the intensity of a lattice with at least two points in each direction is
maximal exactly if `Q·a_i ∈ 2πℤ` for `i = 1, 2, 3`. -/
theorem normSq_crystalSum_lattice_eq_iff (a : Fin 3 → Fin 3 → ℝ) {N : Fin 3 → ℕ}
    (hN : ∀ i, 2 ≤ N i) (Q : Fin 3 → ℝ) :
    normSq (crystalSum (latticePoint a (N := N)) Q) = ∏ i, (N i : ℝ) ^ 2
      ↔ ∀ i, ∃ m : ℤ, Q ⬝ᵥ a i = 2 * π * m := by
  simp only [← fun i => normSq_gratingSum_eq_sq_iff (hN i) (Q ⬝ᵥ a i),
    normSq_crystalSum_lattice_eq_prod]
  refine ⟨fun h i => ?_, fun h => prod_congr rfl fun i _ => h i⟩
  have hpos : ∀ i, (0 : ℝ) < (N i : ℝ) ^ 2 := fun i =>
    pow_pos (Nat.cast_pos.2 (two_pos.trans_le (hN i))) 2
  have h0 : ∀ j, 0 < normSq (gratingSum (N j) (Q ⬝ᵥ a j)) := by
    intro j
    refine (normSq_nonneg _).lt_of_ne fun hj => ?_
    have h1 : (0 : ℝ) < ∏ i, (N i : ℝ) ^ 2 := by
      rw [Fin.prod_univ_three]
      exact mul_pos (mul_pos (hpos 0) (hpos 1)) (hpos 2)
    rw [← h, Finset.prod_eq_zero (Finset.mem_univ j) hj.symm] at h1
    exact lt_irrefl _ h1
  refine (normSq_gratingSum_le_sq _ _).eq_of_not_lt fun hlt => ?_
  exact (Finset.prod_lt_prod₀ (fun j _ => h0 j) (fun j _ => normSq_gratingSum_le_sq _ _)
    ⟨i, Finset.mem_univ i, hlt⟩).ne h

/-- Under Laue's conditions every lattice point lies on one of the planes `Q·x = 2πm`, which have
the distance `2π/|Q|`. -/
theorem exists_dotProduct_latticePoint {a : Fin 3 → Fin 3 → ℝ} {N : Fin 3 → ℕ} {Q : Fin 3 → ℝ}
    (h : ∀ i, ∃ m : ℤ, Q ⬝ᵥ a i = 2 * π * m) (n : ∀ i, Fin (N i)) :
    ∃ m : ℤ, Q ⬝ᵥ latticePoint a n = 2 * π * m := by
  choose m hm using h
  refine ⟨∑ i, (n i : ℕ) * m i, ?_⟩
  rw [latticePoint, dotProduct_sum]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [dotProduct_smul, hm, smul_eq_mul]
  ring

/-! ### Bragg's law -/

/-- Elastic scattering by the angle `2θ` transfers the momentum `2κ sin θ`. -/
theorem radius_sub_of_scattering_angle {k k' : Fin 3 → ℝ} {κ θ : ℝ} (hθ : 0 ≤ θ)
    (hθ' : θ ≤ π) (hk : radius k = κ) (hk' : radius k' = κ)
    (hang : k' ⬝ᵥ k = κ ^ 2 * Real.cos (2 * θ)) :
    radius (k' - k) = 2 * κ * Real.sin θ := by
  have hκ : 0 ≤ κ := hk ▸ radius_nonneg k
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ hθ'
  have h : radiusSq (k' - k) = radiusSq k' + radiusSq k - 2 * (k' ⬝ᵥ k) := by
    simp only [radiusSq, dotProduct, Fin.sum_univ_three, Pi.sub_apply]
    ring
  rw [← radius_sq k, ← radius_sq k', hk, hk', hang, Real.cos_two_mul, Real.cos_sq'] at h
  have e : radiusSq (k' - k) = (2 * κ * Real.sin θ) ^ 2 := by rw [h]; ring
  rw [radius, e, Real.sqrt_sq (mul_nonneg (mul_nonneg two_pos.le hκ) hs)]

/-- **Bragg's law**: elastic scattering of light of wavelength `l` by the angle `2θ` transfers a
momentum of magnitude `2πn/d` exactly if `2d sin θ = nl`. -/
theorem bragg_iff {k k' : Fin 3 → ℝ} {l θ d n : ℝ} (hl : 0 < l) (hθ : 0 ≤ θ) (hθ' : θ ≤ π)
    (hd : d ≠ 0) (hk : radius k = 2 * π / l) (hk' : radius k' = 2 * π / l)
    (hang : k' ⬝ᵥ k = (2 * π / l) ^ 2 * Real.cos (2 * θ)) :
    radius (k' - k) = 2 * π * n / d ↔ 2 * d * Real.sin θ = n * l := by
  rw [radius_sub_of_scattering_angle hθ hθ' hk hk' hang]
  have hπ := Real.pi_ne_zero
  have hl' := hl.ne'
  have e : 2 * (2 * π / l) * Real.sin θ = 2 * π * (2 * d * Real.sin θ) / (l * d) := by
    field_simp
  have e' : 2 * π * n / d = 2 * π * (n * l) / (l * d) := by field_simp
  rw [e, e', div_left_inj₀ (mul_ne_zero hl' hd), mul_right_inj' Real.two_pi_pos.ne']

/-! ### Extinctions -/

/-- The momentum transfer `(2π/A)(h, k, l)` of a cubic lattice of constant `A`. -/
noncomputable def cubicTransfer (A : ℝ) (h : Fin 3 → ℤ) : Fin 3 → ℝ :=
  fun i => 2 * π / A * h i

/-- The basis of the body-centred cubic lattice. -/
noncomputable def bccBasis (A : ℝ) : Fin 2 → Fin 3 → ℝ :=
  ![![0, 0, 0], ![A / 2, A / 2, A / 2]]

/-- The basis of the face-centred cubic lattice. -/
noncomputable def fccBasis (A : ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![![0, 0, 0], ![0, A / 2, A / 2], ![A / 2, 0, A / 2], ![A / 2, A / 2, 0]]

/-- The two atoms of diamond on each point of the face-centred cubic lattice. -/
noncomputable def diamondPair (A : ℝ) : Fin 2 → Fin 3 → ℝ :=
  ![![0, 0, 0], ![A / 4, A / 4, A / 4]]

private theorem exp_neg_pi_mul_int (n : ℤ) : exp (-(I * (π * n : ℝ))) = (-1) ^ n := by
  have h : -(I * (π * n : ℝ)) = (n : ℂ) * -(π * I) := by
    push_cast
    ring
  rw [h, exp_intCast_mul, exp_neg, exp_pi_mul_I, inv_neg_one]

private theorem cubicTransfer_dot {A : ℝ} (hA : A ≠ 0) (h : Fin 3 → ℤ) (x y z : ℝ) :
    cubicTransfer A h ⬝ᵥ ![x * A, y * A, z * A] = 2 * π * (h 0 * x + h 1 * y + h 2 * z) := by
  simp only [cubicTransfer, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  field_simp

theorem structureFactor_bcc {A : ℝ} (hA : A ≠ 0) (h : Fin 3 → ℤ) :
    crystalSum (bccBasis A) (cubicTransfer A h) = 1 + (-1) ^ (h 0 + h 1 + h 2) := by
  have e0 : cubicTransfer A h ⬝ᵥ ![0, 0, 0] = 0 := by
    simp [dotProduct, Fin.sum_univ_three]
  have e1 : cubicTransfer A h ⬝ᵥ ![A / 2, A / 2, A / 2] = π * ((h 0 + h 1 + h 2 : ℤ) : ℝ) := by
    have e : ![A / 2, A / 2, A / 2] = ![1 / 2 * A, 1 / 2 * A, 1 / 2 * A] := by
      congr 1 <;> ring_nf
    rw [e, cubicTransfer_dot hA]
    push_cast
    ring
  simp only [crystalSum, bccBasis, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, e0, e1, exp_neg_pi_mul_int]
  simp

/-- **Body-centred cubic**: the reflection is missing exactly if `h + k + l` is odd. -/
theorem structureFactor_bcc_eq_zero_iff {A : ℝ} (hA : A ≠ 0) (h : Fin 3 → ℤ) :
    crystalSum (bccBasis A) (cubicTransfer A h) = 0 ↔ Odd (h 0 + h 1 + h 2) := by
  rw [structureFactor_bcc hA]
  rcases Int.even_or_odd (h 0 + h 1 + h 2) with he | ho
  · rw [he.neg_one_zpow]
    exact iff_of_false (by norm_num) (Int.not_odd_iff_even.2 he)
  · rw [ho.neg_one_zpow]
    exact iff_of_true (by norm_num) ho

theorem structureFactor_fcc {A : ℝ} (hA : A ≠ 0) (h : Fin 3 → ℤ) :
    crystalSum (fccBasis A) (cubicTransfer A h)
      = 1 + (-1) ^ (h 1 + h 2) + (-1) ^ (h 0 + h 2) + (-1) ^ (h 0 + h 1) := by
  have e0 : cubicTransfer A h ⬝ᵥ ![0, 0, 0] = 0 := by
    simp [dotProduct, Fin.sum_univ_three]
  have e1 : cubicTransfer A h ⬝ᵥ ![0, A / 2, A / 2] = π * ((h 1 + h 2 : ℤ) : ℝ) := by
    have e : ![0, A / 2, A / 2] = ![0 * A, 1 / 2 * A, 1 / 2 * A] := by congr 1 <;> ring_nf
    rw [e, cubicTransfer_dot hA]
    push_cast
    ring
  have e2 : cubicTransfer A h ⬝ᵥ ![A / 2, 0, A / 2] = π * ((h 0 + h 2 : ℤ) : ℝ) := by
    have e : ![A / 2, 0, A / 2] = ![1 / 2 * A, 0 * A, 1 / 2 * A] := by congr 1 <;> ring_nf
    rw [e, cubicTransfer_dot hA]
    push_cast
    ring
  have e3 : cubicTransfer A h ⬝ᵥ ![A / 2, A / 2, 0] = π * ((h 0 + h 1 : ℤ) : ℝ) := by
    have e : ![A / 2, A / 2, 0] = ![1 / 2 * A, 1 / 2 * A, 0 * A] := by congr 1 <;> ring_nf
    rw [e, cubicTransfer_dot hA]
    push_cast
    ring
  simp only [crystalSum, fccBasis, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, e0, e1, e2,
    e3, exp_neg_pi_mul_int]
  simp

/-- **Face-centred cubic**: the reflection is present exactly if `h`, `k`, `l` are all even or all
odd. -/
theorem structureFactor_fcc_eq_zero_iff {A : ℝ} (hA : A ≠ 0) (h : Fin 3 → ℤ) :
    crystalSum (fccBasis A) (cubicTransfer A h) = 0
      ↔ ¬((Even (h 0) ↔ Even (h 1)) ∧ (Even (h 1) ↔ Even (h 2))) := by
  have key : ∀ m n : ℤ, ((-1 : ℂ)) ^ (m + n) = if (Even m ↔ Even n) then 1 else -1 := by
    intro m n
    split_ifs with hp
    · exact (Int.even_add.2 hp).neg_one_zpow
    · exact (Int.not_even_iff_odd.1 (mt Int.even_add.1 hp)).neg_one_zpow
  rw [structureFactor_fcc hA, key, key, key]
  by_cases h0 : Even (h 0) <;> by_cases h1 : Even (h 1) <;> by_cases h2 : Even (h 2) <;>
    simp [h0, h1, h2] <;> norm_num

/-- **Diamond**: the reflection is missing exactly if it is missing for the face-centred cubic
lattice or `h + k + l ≡ 2 (mod 4)`. -/
theorem structureFactor_diamond_eq_zero_iff {A : ℝ} (hA : A ≠ 0) (h : Fin 3 → ℤ) :
    crystalSum (fun p : Fin 4 × Fin 2 => fccBasis A p.1 + diamondPair A p.2) (cubicTransfer A h)
        = 0
      ↔ ¬((Even (h 0) ↔ Even (h 1)) ∧ (Even (h 1) ↔ Even (h 2)))
        ∨ (h 0 + h 1 + h 2) % 4 = 2 := by
  rw [crystalSum_add, mul_eq_zero, structureFactor_fcc_eq_zero_iff hA]
  refine or_congr_right ?_
  set n := h 0 + h 1 + h 2 with hn
  have e0 : cubicTransfer A h ⬝ᵥ ![0, 0, 0] = 0 := by
    simp [dotProduct, Fin.sum_univ_three]
  have e1 : cubicTransfer A h ⬝ᵥ ![A / 4, A / 4, A / 4] = π / 2 * n := by
    have e : ![A / 4, A / 4, A / 4] = ![1 / 4 * A, 1 / 4 * A, 1 / 4 * A] := by
      congr 1 <;> ring_nf
    rw [e, cubicTransfer_dot hA, hn]
    push_cast
    ring
  have h2 : crystalSum (diamondPair A) (cubicTransfer A h) = 1 + exp (-(I * (π / 2 * n : ℝ))) := by
    simp only [crystalSum, diamondPair, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, e0, e1]
    simp
  have h3 : exp (-(I * (π / 2 * n : ℝ))) = -1 ↔ ∃ m : ℤ, n = 4 * m + 2 := by
    rw [← exp_pi_mul_I, exp_eq_exp_iff_exists_int]
    have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨-m - 1, ?_⟩
      have h4 : (n : ℂ) = 4 * (-m - 1) + 2 := by
        refine mul_left_cancel₀ hπ ?_
        push_cast at hm
        linear_combination (-2 : ℂ) * hm
      exact_mod_cast h4
    · rintro ⟨m, hm⟩
      refine ⟨-m - 1, ?_⟩
      rw [hm]
      push_cast
      ring
  rw [h2, add_comm, add_eq_zero_iff_eq_neg, h3]
  constructor
  · rintro ⟨m, hm⟩
    omega
  · intro hm
    exact ⟨n / 4, by omega⟩

/-! ### Thermal motion -/

/-- **Debye and Waller**: if the scatterers are displaced by pairwise independent random vectors
`u_j` with a common characteristic function, `E e^{-iQ·u_j} = χ`, then the mean intensity is the
sharp pattern weakened by `|χ|²`, plus a diffuse background of `N (1 - |χ|²)`. -/
theorem integral_normSq_crystalSum_displaced {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (r : β → Fin 3 → ℝ) (u : β → Ω → Fin 3 → ℝ)
    (hu : ∀ j, Measurable (u j)) (hi : Pairwise fun i j => IndepFun (u i) (u j) P)
    (Q : Fin 3 → ℝ) {χ : ℂ} (hχ : ∀ j, ∫ ω, exp (-(I * (Q ⬝ᵥ u j ω : ℝ))) ∂P = χ) :
    ∫ ω, normSq (crystalSum (fun j => r j + u j ω) Q) ∂P
      = normSq χ * normSq (crystalSum r Q) + Fintype.card β * (1 - normSq χ) := by
  classical
  set f : (Fin 3 → ℝ) → ℂ := fun v => exp (-(I * (Q ⬝ᵥ v : ℝ))) with hf
  have hfc : Continuous f := by
    simp only [hf, dotProduct]
    fun_prop
  have hf1 : ∀ v, ‖f v‖ = 1 := by
    intro v
    rw [hf]
    dsimp only
    rw [show -(I * (Q ⬝ᵥ v : ℝ)) = I * ((-(Q ⬝ᵥ v) : ℝ) : ℂ) by push_cast; ring,
      norm_exp_I_mul_ofReal]
  have hfm : ∀ j, AEStronglyMeasurable (fun ω => f (u j ω)) P := fun j =>
    (hfc.measurable.comp (hu j)).aestronglyMeasurable
  have hint : ∀ j l, Integrable (fun ω => f (u j ω) * conj (f (u l ω))) P := by
    intro j l
    refine Integrable.of_bound ((hfm j).mul (continuous_conj.comp_aestronglyMeasurable (hfm l))) 1
      (ae_of_all _ fun ω => ?_)
    rw [norm_mul, RCLike.norm_conj, hf1, hf1, one_mul]
  have hE : ∀ j l, ∫ ω, f (u j ω) * conj (f (u l ω)) ∂P
      = (normSq χ : ℂ) + if j = l then 1 - (normSq χ : ℂ) else 0 := by
    intro j l
    split_ifs with h
    · subst h
      have e : ∀ ω, f (u j ω) * conj (f (u j ω)) = 1 := by
        intro ω
        rw [mul_conj, normSq_eq_norm_sq, hf1, one_pow, ofReal_one]
      simp [e]
    · have hind : IndepFun (fun ω => f (u j ω)) (fun ω => conj (f (u l ω))) P :=
        (hi h).comp hfc.measurable (continuous_conj.comp hfc).measurable
      rw [hind.integral_fun_mul_eq_mul_integral (hfm j)
        (continuous_conj.comp_aestronglyMeasurable (hfm l)), integral_conj, hχ, hχ, mul_conj,
        add_zero]
  have hsq : ∀ z : β → ℂ, ((normSq (∑ j, z j) : ℝ) : ℂ) = ∑ j, ∑ l, z j * conj (z l) := by
    intro z
    rw [← mul_conj, map_sum, sum_mul_sum]
  have hterm : ∀ j ω, exp (-(I * (Q ⬝ᵥ (r j + u j ω) : ℝ))) = f (r j) * f (u j ω) := by
    intro j ω
    rw [hf]
    dsimp only
    rw [← exp_add, dotProduct_add]
    push_cast
    ring_nf
  have hexp : ∀ ω, ((normSq (crystalSum (fun j => r j + u j ω) Q) : ℝ) : ℂ)
      = ∑ j, ∑ l, f (r j) * conj (f (r l)) * (f (u j ω) * conj (f (u l ω))) := by
    intro ω
    simp only [crystalSum, hterm]
    rw [hsq]
    refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    rw [map_mul]
    ring
  apply ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [hexp]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => (hint j l).const_mul _]
  have h1 : ∀ j, ∫ ω, ∑ l, f (r j) * conj (f (r l)) * (f (u j ω) * conj (f (u l ω))) ∂P
      = ∑ l, (f (r j) * conj (f (r l)) * (normSq χ : ℂ)
          + if j = l then 1 - (normSq χ : ℂ) else 0) := by
    intro j
    rw [integral_finsetSum _ fun l _ => (hint j l).const_mul _]
    refine sum_congr rfl fun l _ => ?_
    rw [integral_const_mul, hE, mul_add, mul_ite, mul_zero]
    congr 1
    split_ifs with h
    · rw [h, mul_conj, normSq_eq_norm_sq, hf1, one_pow, ofReal_one, one_mul]
    · rfl
  simp only [h1, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
    nsmul_eq_mul]
  have h2 : ∑ j, ∑ l, f (r j) * conj (f (r l)) * (normSq χ : ℂ)
      = (normSq χ : ℂ) * (normSq (crystalSum r Q) : ℝ) := by
    rw [crystalSum, hsq, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun l _ => mul_comm _ _
  rw [h2]
  push_cast
  ring

end PhysicsMath.Optics.Diffraction
