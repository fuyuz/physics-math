module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.ClassicalMechanics.Integrable.LaxPair
public import PhysicsMath.ClassicalMechanics.Integrable.UnitMass

/-!
# The system of Calogero and Moser

`N` particles of unit mass on a line with the repulsion `g²/(qᵢ - qⱼ)²` between every two, and an
optional harmonic potential `½ ω² qᵢ²`:
`H = ½ ∑ pᵢ² + g² ∑_{i<j} (qᵢ - qⱼ)⁻² + ½ ω² ∑ qᵢ²`.
The form of the interaction is an input that describes the system; no new postulate is used and
everything is exact.

Hamilton's equations are equivalent to the matrix equations `L' = [B, L] - ω² Q` and
`Q' = L + [B, Q]` with `Q = diag q`; for `ω = 0` the first one says that `(L, B)` is a Lax pair.
The particles never meet. The explicit solution is in `CalogeroSolution.lean`.

## Main definitions
- `IsCalogeroSolution g ω q p`: Hamilton's equations, with different positions
- `calogeroHamiltonian`, `calogeroL`, `calogeroB`, `calogeroQ`

## Main results
- `solvesHamilton_calogero_iff`
- `IsCalogeroSolution.hasDerivAtEntries_L`, `..._Q`: the matrix equations
- `IsCalogeroSolution.isLaxPair`
- `trace_calogeroL_sq`: `tr L² = 2H` for `ω = 0`
- `IsCalogeroSolution.energy_eq`, `IsCalogeroSolution.le_abs_sub`: `|qᵢ - qⱼ| ≥ |g|/√E`
- `isCalogeroSolution_two`: a solution of two particles

## Not covered
The trigonometric and elliptic potentials of Sutherland and Moser, other root systems, and the
quantum system.

## References
- F. Calogero, *Solution of the One-Dimensional N-Body Problems with Quadratic and/or Inversely
  Quadratic Pair Potentials*, J. Math. Phys. **12**, 419 (1971)
- J. Moser, *Three integrable Hamiltonian systems connected with isospectral deformations*,
  Adv. Math. **16**, 197 (1975)
-/

@[expose] public section

open Matrix Finset Complex PhysicsMath.Mathematics

namespace PhysicsMath.ClassicalMechanics.Integrable

variable {N : ℕ} {g ω : ℝ}

/-- **The equations of Calogero and Moser**: `qᵢ' = pᵢ` and
`pᵢ' = 2 g² ∑ⱼ (qᵢ - qⱼ)⁻³ - ω² qᵢ`, with particles at different positions. The term `j = i` of
the sum is zero, since `0⁻¹ = 0`. -/
structure IsCalogeroSolution (g ω : ℝ) (q p : ℝ → Fin N → ℝ) : Prop where
  /-- No two particles are at the same place. -/
  injective : ∀ t, Function.Injective (q t)
  /-- `q' = p`. -/
  velocity : ∀ t i, HasDerivAt (fun s => q s i) (p t i) t
  /-- Newton's law. -/
  force : ∀ t i, HasDerivAt (fun s => p s i)
    (2 * g ^ 2 * ∑ j, ((q t i - q t j)⁻¹) ^ 3 - ω ^ 2 * q t i) t

/-- The potential `g² ∑_{i<j} (qᵢ - qⱼ)⁻² + ½ ω² ∑ qᵢ²`; each pair is counted twice in the double
sum. -/
noncomputable def calogeroPotential (g ω : ℝ) (q : Fin N → ℝ) : ℝ :=
  g ^ 2 / 2 * ∑ i, ∑ j, ((q i - q j)⁻¹) ^ 2 + ω ^ 2 / 2 * ∑ i, q i ^ 2

/-- The energy `½ ∑ pᵢ² + V(q)`. -/
noncomputable def calogeroEnergy (g ω : ℝ) (q p : Fin N → ℝ) : ℝ :=
  (∑ i, p i ^ 2) / 2 + calogeroPotential g ω q

theorem isOpen_injective : IsOpen {q : Fin N → ℝ | Function.Injective q} := by
  have e : {q : Fin N → ℝ | Function.Injective q}
      = ⋂ i, ⋂ j, {q | i ≠ j → q i ≠ q j} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i j hij => h.ne hij, fun h i j hq => not_imp_not.1 (h i j) hq⟩
  rw [e]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases h : i = j
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, forall_const]
    exact isOpen_ne_fun (continuous_apply i) (continuous_apply j)

theorem contDiffOn_calogeroPotential (g ω : ℝ) :
    ContDiffOn ℝ 2 (calogeroPotential (N := N) g ω) {q | Function.Injective q} := by
  have c : ∀ i : Fin N, ContDiff ℝ 2 fun q : Fin N → ℝ => q i := contDiff_pi.1 contDiff_id
  refine (contDiffOn_const.mul (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_)).add
    (contDiff_const.mul (ContDiff.sum fun i _ => (c i).pow 2)).contDiffOn
  by_cases h : i = j
  · simp only [h, sub_self, _root_.inv_zero]
    exact contDiffOn_const
  · exact (((c i).sub (c j)).contDiffOn.inv fun q hq =>
      sub_ne_zero.2 ((show Function.Injective q from hq).ne h)).pow 2

/-- The derivative of the potential along a curve of positions. -/
theorem hasDerivAt_calogeroPotential {q : ℝ → Fin N → ℝ} {v : Fin N → ℝ} {t : ℝ}
    (hinj : Function.Injective (q t)) (hq : ∀ i, HasDerivAt (fun s => q s i) (v i) t) :
    HasDerivAt (fun s => calogeroPotential g ω (q s))
      (-∑ i, v i * (2 * g ^ 2 * ∑ j, ((q t i - q t j)⁻¹) ^ 3 - ω ^ 2 * q t i)) t := by
  have pair : ∀ i j, HasDerivAt (fun s => ((q s i - q s j)⁻¹) ^ 2)
      (-2 * ((q t i - q t j)⁻¹) ^ 3 * (v i - v j)) t := by
    intro i j
    by_cases h : i = j
    · subst h
      simpa using hasDerivAt_const t (0 : ℝ)
    · have h0 : q t i - q t j ≠ 0 := sub_ne_zero.2 (hinj.ne h)
      refine ((((hq i).fun_sub (hq j)).fun_inv h0).fun_pow 2).congr_deriv ?_
      push_cast
      field_simp
  have h1 := HasDerivAt.fun_sum (u := univ) fun i (_ : i ∈ univ) =>
    HasDerivAt.fun_sum (u := univ) fun j (_ : j ∈ univ) => pair i j
  have h2 := HasDerivAt.fun_sum (u := univ) fun i (_ : i ∈ univ) => (hq i).fun_pow 2
  refine ((h1.const_mul (g ^ 2 / 2)).fun_add (h2.const_mul (ω ^ 2 / 2))).congr_deriv ?_
  have swap : ∑ i, ∑ j, ((q t i - q t j)⁻¹) ^ 3 * v j
      = -∑ i, ∑ j, ((q t i - q t j)⁻¹) ^ 3 * v i := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← neg_sub (q t i), inv_neg]
    ring
  have e : ∑ i, ∑ j, -2 * ((q t i - q t j)⁻¹) ^ 3 * (v i - v j)
      = -4 * ∑ i, ∑ j, ((q t i - q t j)⁻¹) ^ 3 * v i := by
    have split : ∀ i j, -2 * ((q t i - q t j)⁻¹) ^ 3 * (v i - v j)
        = -2 * (((q t i - q t j)⁻¹) ^ 3 * v i) + 2 * (((q t i - q t j)⁻¹) ^ 3 * v j) :=
      fun i j => by ring
    simp only [split, sum_add_distrib, ← mul_sum]
    rw [swap]
    ring
  have f : ∑ i, v i * (2 * g ^ 2 * ∑ j, ((q t i - q t j)⁻¹) ^ 3 - ω ^ 2 * q t i)
      = 2 * g ^ 2 * (∑ i, ∑ j, ((q t i - q t j)⁻¹) ^ 3 * v i)
        - ω ^ 2 * ∑ i, v i * q t i := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul]
    ring
  have h3 : ∑ i, ((2 : ℕ) : ℝ) * q t i ^ (2 - 1) * v i = 2 * ∑ i, v i * q t i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by
      push_cast
      ring
  rw [e, f, h3]
  ring

/-- `-∂V/∂qᵢ = 2 g² ∑ⱼ (qᵢ - qⱼ)⁻³ - ω² qᵢ`. -/
theorem fderiv_calogeroPotential {q : Fin N → ℝ} (hq : Function.Injective q) (i : Fin N) :
    fderiv ℝ (calogeroPotential g ω) q (Pi.single i 1)
      = -(2 * g ^ 2 * ∑ j, ((q i - q j)⁻¹) ^ 3 - ω ^ 2 * q i) := by
  set v : Fin N → ℝ := Pi.single i 1 with hv
  have hline : ∀ j, HasDerivAt (fun s : ℝ => (q + s • v) j) (v j) 0 := fun j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (q j)
  have h1 := hasDerivAt_calogeroPotential (g := g) (ω := ω) (q := fun s : ℝ => q + s • v)
    (t := 0) (by simpa using hq) hline
  have hf : HasFDerivAt (calogeroPotential g ω) (fderiv ℝ (calogeroPotential g ω) q)
      (q + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (((contDiffOn_calogeroPotential g ω).contDiffAt
      (isOpen_injective.mem_nhds hq)).differentiableAt two_ne_zero).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have h2 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => q + s • v) 0 hf hl
  rw [show fderiv ℝ (calogeroPotential g ω) q v = _ from h2.unique h1]
  simp [hv, Pi.single_apply]

/-- The Hamiltonian of Calogero and Moser, for particles at different positions. -/
noncomputable def calogeroHamiltonian (N : ℕ) (g ω : ℝ) : Hamiltonian (Fin N → ℝ) :=
  unitMassHamiltonian (calogeroPotential g ω) _ isOpen_injective
    (contDiffOn_calogeroPotential g ω)

/-- **Hamilton's equations** of the Hamiltonian of Calogero and Moser are the equations of
`IsCalogeroSolution`. -/
theorem solvesHamilton_calogero_iff (q : ℝ → Fin N → ℝ) (P : ℝ → StrongDual ℝ (Fin N → ℝ)) :
    SolvesHamilton (calogeroHamiltonian N g ω) q P
      ↔ IsCalogeroSolution g ω q fun t i => P t (Pi.single i 1) := by
  rw [calogeroHamiltonian, solvesHamilton_unitMass_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun t i => (h3 t i).congr_deriv ?_⟩
    rw [fderiv_calogeroPotential (h1 t), neg_neg]
  · intro h
    refine ⟨h.injective, h.velocity, fun t i => (h.force t i).congr_deriv ?_⟩
    rw [fderiv_calogeroPotential (h.injective t), neg_neg]

namespace IsCalogeroSolution

variable {q p : ℝ → Fin N → ℝ}

/-- **Conservation of energy.** -/
theorem energy_eq (h : IsCalogeroSolution g ω q p) (t : ℝ) :
    calogeroEnergy g ω (q t) (p t) = calogeroEnergy g ω (q 0) (p 0) := by
  have d : ∀ s, HasDerivAt (fun s => calogeroEnergy g ω (q s) (p s)) 0 s := by
    intro s
    have h1 := (HasDerivAt.fun_sum (u := univ) fun i (_ : i ∈ univ) =>
      (h.force s i).fun_pow 2).div_const 2
    have h2 := hasDerivAt_calogeroPotential (g := g) (ω := ω) (h.injective s) (h.velocity s)
    refine (h1.fun_add h2).congr_deriv ?_
    rw [← sub_eq_add_neg, sub_eq_zero, sum_div]
    exact sum_congr rfl fun i _ => by
      push_cast
      ring
  exact is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0

/-- **The particles never meet**: `|qᵢ - qⱼ| ≥ |g|/√E` with the energy `E`. -/
theorem le_abs_sub (h : IsCalogeroSolution g ω q p) {i j : Fin N} (hij : i ≠ j) (t : ℝ) :
    |g| / √(calogeroEnergy g ω (q 0) (p 0)) ≤ |q t i - q t j| := by
  set E := calogeroEnergy g ω (q 0) (p 0) with hE
  set f : Fin N → Fin N → ℝ := fun a b => ((q t a - q t b)⁻¹) ^ 2 with hf
  have two : f i j + f j i ≤ ∑ a, ∑ b, f a b := by
    have h1 : ∑ a ∈ ({i, j} : Finset (Fin N)), ∑ b, f a b ≤ ∑ a, ∑ b, f a b :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ =>
        sum_nonneg fun b _ => sq_nonneg _
    rw [sum_pair hij] at h1
    exact (add_le_add (single_le_sum (f := f i) (fun _ _ => sq_nonneg _) (mem_univ j))
      (single_le_sum (f := f j) (fun _ _ => sq_nonneg _) (mem_univ i))).trans h1
  have sym : f j i = f i j := by
    simp only [hf]
    rw [← neg_sub, inv_neg, neg_sq]
  have key : g ^ 2 * f i j ≤ E := by
    rw [hE, ← h.energy_eq t, calogeroEnergy, calogeroPotential]
    have h1 : g ^ 2 * f i j ≤ g ^ 2 / 2 * ∑ a, ∑ b, f a b := by
      have := mul_le_mul_of_nonneg_left two (div_nonneg (sq_nonneg g) zero_le_two)
      rw [sym] at this
      linarith
    have h2 : 0 ≤ (∑ a, p t a ^ 2) / 2 :=
      div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) zero_le_two
    have h3 : 0 ≤ ω ^ 2 / 2 * ∑ a, q t a ^ 2 :=
      mul_nonneg (div_nonneg (sq_nonneg _) zero_le_two) (sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  have hd : 0 < |q t i - q t j| := abs_pos.2 (sub_ne_zero.2 ((h.injective t).ne hij))
  have hE0 : 0 ≤ E := (mul_nonneg (sq_nonneg g) (sq_nonneg _)).trans key
  have k2 : g ^ 2 ≤ E * |q t i - q t j| ^ 2 := by
    have hne : q t i - q t j ≠ 0 := abs_pos.1 hd
    have := mul_le_mul_of_nonneg_right key (sq_nonneg (q t i - q t j))
    simp only [hf] at this
    rw [sq_abs]
    refine le_trans (le_of_eq ?_) this
    field_simp
  have k3 : |g| ≤ √E * |q t i - q t j| := by
    have := Real.sqrt_le_sqrt k2
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul hE0, Real.sqrt_sq (abs_nonneg _)] at this
  exact div_le_of_le_mul₀ (Real.sqrt_nonneg _) (abs_nonneg _) (by rwa [mul_comm])

end IsCalogeroSolution

/-! ### The matrices -/

/-- The matrix `L` with `p` on the diagonal and `i g / (qⱼ - qₖ)` elsewhere. -/
noncomputable def calogeroL (g : ℝ) (q p : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k => if j = k then (p j : ℂ) else I * g * ((q j : ℂ) - q k)⁻¹

/-- The matrix `B` with `i g / (qⱼ - qₖ)²` off the diagonal and `-i g ∑ₗ (qⱼ - qₗ)⁻²` on it. -/
noncomputable def calogeroB (g : ℝ) (q : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k => if j = k then -(I * g) * ∑ l, (((q j : ℂ) - q l)⁻¹) ^ 2
    else I * g * (((q j : ℂ) - q k)⁻¹) ^ 2

/-- The matrix `Q = diag q` of the positions. -/
noncomputable def calogeroQ (q : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  diagonal fun i => (q i : ℂ)

theorem isHermitian_calogeroL (g : ℝ) (q p : Fin N → ℝ) : (calogeroL g q p).IsHermitian := by
  ext j k
  rcases eq_or_ne j k with rfl | h
  · simp [calogeroL]
  · simp only [conjTranspose_apply, calogeroL, of_apply, ite_eq_right h, ite_eq_right h.symm,
      star_def, map_mul, map_inv₀, map_sub, conj_I, conj_ofReal]
    rw [← neg_sub (q j : ℂ), inv_neg]
    ring

theorem conjTranspose_calogeroB (g : ℝ) (q : Fin N → ℝ) :
    (calogeroB g q)ᴴ = -calogeroB g q := by
  ext j k
  rcases eq_or_ne j k with rfl | h
  · simp [calogeroB]
  · simp only [conjTranspose_apply, calogeroB, of_apply, ite_eq_right h, ite_eq_right h.symm,
      Matrix.neg_apply, star_def, map_mul, map_pow, map_inv₀, map_sub, conj_I, conj_ofReal]
    rw [← neg_sub (q j : ℂ), inv_neg]
    ring

private theorem comm_diag (g : ℝ) {q p : Fin N → ℝ} (j : Fin N) :
    (calogeroB g q * calogeroL g q p - calogeroL g q p * calogeroB g q) j j
      = 2 * (g : ℂ) ^ 2 * ∑ l, (((q j : ℂ) - q l)⁻¹) ^ 3 := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rcases eq_or_ne j l with rfl | h
  · simp [mul_comm]
  · simp only [calogeroB, calogeroL, of_apply, ite_eq_right h, ite_eq_right h.symm]
    rw [← neg_sub (q j : ℂ) (q l), inv_neg]
    linear_combination (-2 * (g : ℂ) ^ 2 * (((q j : ℂ) - q l)⁻¹) ^ 3) * I_sq

private theorem comm_off (g : ℝ) {q p : Fin N → ℝ} (hq : Function.Injective q) {j k : Fin N}
    (hjk : j ≠ k) :
    (calogeroB g q * calogeroL g q p - calogeroL g q p * calogeroB g q) j k
      = -(I * g) * ((p j : ℂ) - p k) * (((q j : ℂ) - q k)⁻¹) ^ 2 := by
  have ne : ∀ a b : Fin N, a ≠ b → (q a : ℂ) - q b ≠ 0 := fun a b h =>
    sub_ne_zero.2 fun e => h (hq (ofReal_injective e))
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← sum_sub_distrib]
  set s := (univ.erase j).erase k with hs
  have split : ∀ f : Fin N → ℂ, ∑ m, f m = f j + f k + ∑ m ∈ s, f m := fun f => by
    rw [← add_sum_erase _ f (mem_univ j),
      ← add_sum_erase _ f (mem_erase.2 ⟨hjk.symm, mem_univ k⟩), add_assoc]
  have rest : ∑ m ∈ s, (calogeroB g q j m * calogeroL g q p m k
      - calogeroL g q p j m * calogeroB g q m k)
      = ∑ m ∈ s, I * g * calogeroL g q p j k
        * ((((q j : ℂ) - q m)⁻¹) ^ 2 - (((q k : ℂ) - q m)⁻¹) ^ 2) := by
    refine sum_congr rfl fun m hm => ?_
    have mk : m ≠ k := (mem_erase.1 hm).1
    have mj : m ≠ j := (mem_erase.1 (mem_erase.1 hm).2).1
    simp only [calogeroB, calogeroL, of_apply, ite_eq_right hjk, ite_eq_right mk,
      ite_eq_right mj.symm]
    have u := ne j m mj.symm
    have v := ne m k mk
    have w := ne j k hjk
    have ew : (q j : ℂ) - q k = ((q j : ℂ) - q m) + ((q m : ℂ) - q k) := by ring
    rw [← neg_sub (q m : ℂ) (q k), inv_neg, neg_sq, ew]
    rw [ew] at w
    generalize (q j : ℂ) - q m = a at *
    generalize (q m : ℂ) - q k = b at *
    field_simp
    ring
  have diag : calogeroB g q j j - calogeroB g q k k
      = -(I * g) * ∑ m ∈ s,
        ((((q j : ℂ) - q m)⁻¹) ^ 2 - (((q k : ℂ) - q m)⁻¹) ^ 2) := by
    simp only [calogeroB, of_apply, ite_true]
    rw [split, split (fun l => (((q k : ℂ) - q l)⁻¹) ^ 2), sum_sub_distrib,
      ← neg_sub (q j : ℂ) (q k), inv_neg]
    simp only [sub_self, _root_.inv_zero]
    ring
  rw [split, rest, ← mul_sum]
  have e : ∑ m ∈ s, ((((q j : ℂ) - q m)⁻¹) ^ 2 - (((q k : ℂ) - q m)⁻¹) ^ 2)
      = ∑ m ∈ s, ((((q j : ℂ) - q m)⁻¹) ^ 2 - (((q k : ℂ) - q m)⁻¹) ^ 2) := rfl
  have Ljj : calogeroL g q p j j = p j := by simp [calogeroL]
  have Lkk : calogeroL g q p k k = p k := by simp [calogeroL]
  have Bjk : calogeroB g q j k = I * g * (((q j : ℂ) - q k)⁻¹) ^ 2 := by
    simp [calogeroB, hjk]
  rw [Ljj, Lkk, Bjk]
  linear_combination calogeroL g q p j k * diag

namespace IsCalogeroSolution

variable {q p : ℝ → Fin N → ℝ}

/-- `L' = [B, L] - ω² Q`. -/
theorem hasDerivAtEntries_L (h : IsCalogeroSolution g ω q p) (t : ℝ) :
    HasDerivAtEntries (fun s => calogeroL g (q s) (p s))
      (calogeroB g (q t) * calogeroL g (q t) (p t)
        - calogeroL g (q t) (p t) * calogeroB g (q t) - (ω : ℂ) ^ 2 • calogeroQ (q t)) t := by
  intro j k
  rw [Matrix.sub_apply, Matrix.smul_apply]
  rcases eq_or_ne j k with rfl | hjk
  · rw [comm_diag]
    simp only [calogeroL, of_apply, ite_true, calogeroQ, diagonal_apply_eq, smul_eq_mul]
    refine (h.force t j).ofReal_comp.congr_deriv ?_
    push_cast
    ring
  · rw [comm_off g (h.injective t) hjk]
    simp only [calogeroL, of_apply, ite_eq_right hjk, calogeroQ, diagonal_apply_ne _ hjk,
      smul_zero, sub_zero]
    have h0 : (q t j : ℂ) - q t k ≠ 0 :=
      sub_ne_zero.2 fun e => hjk (h.injective t (ofReal_injective e))
    refine ((((h.velocity t j).ofReal_comp.fun_sub (h.velocity t k).ofReal_comp).fun_inv
      h0).const_mul (I * g)).congr_deriv ?_
    rw [inv_pow, div_eq_mul_inv]
    ring

/-- `Q' = L + [B, Q]`. -/
theorem hasDerivAtEntries_Q (h : IsCalogeroSolution g ω q p) (t : ℝ) :
    HasDerivAtEntries (fun s => calogeroQ (q s))
      (calogeroL g (q t) (p t)
        + (calogeroB g (q t) * calogeroQ (q t) - calogeroQ (q t) * calogeroB g (q t))) t := by
  intro j k
  rw [Matrix.add_apply, Matrix.sub_apply, calogeroQ, mul_diagonal, diagonal_mul]
  rcases eq_or_ne j k with rfl | hjk
  · have e : ∀ s, calogeroQ (q s) j j = q s j := fun s => diagonal_apply_eq _ _
    simp only [e, calogeroL, of_apply, ite_true]
    refine (h.velocity t j).ofReal_comp.congr_deriv ?_
    ring
  · have e : ∀ s, calogeroQ (q s) j k = 0 := fun s => diagonal_apply_ne _ hjk
    simp only [e, calogeroL, calogeroB, of_apply, ite_eq_right hjk]
    have h0 : (q t j : ℂ) - q t k ≠ 0 :=
      sub_ne_zero.2 fun e => hjk (h.injective t (ofReal_injective e))
    refine (hasDerivAt_const t (0 : ℂ)).congr_deriv ?_
    field_simp
    ring

/-- **The Lax pair of Calogero and Moser**, without a harmonic potential. -/
theorem isLaxPair (h : IsCalogeroSolution g 0 q p) :
    IsLaxPair (fun t => calogeroL g (q t) (p t)) (fun t => calogeroB g (q t)) := fun t => by
  refine (h.hasDerivAtEntries_L t).congr_deriv ?_
  rw [ofReal_zero, zero_pow two_ne_zero, zero_smul, sub_zero]

theorem continuous_B (h : IsCalogeroSolution g ω q p) :
    Continuous fun t => calogeroB g (q t) := by
  have c : ∀ i, Continuous fun t => (q t i : ℂ) := fun i =>
    continuous_ofReal.comp
      (continuous_iff_continuousAt.2 fun t => (h.velocity t i).continuousAt)
  have inv : ∀ i j, Continuous fun t => ((q t i : ℂ) - q t j)⁻¹ := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · simp only [sub_self, _root_.inv_zero]
      exact continuous_const
    · exact ((c i).sub (c j)).inv₀ fun t =>
        sub_ne_zero.2 fun e => hij (h.injective t (ofReal_injective e))
  refine continuous_matrix fun j k => ?_
  simp only [calogeroB, of_apply]
  split_ifs
  · exact continuous_const.mul (continuous_finsetSum _ fun l _ => (inv j l).pow 2)
  · exact continuous_const.mul ((inv j k).pow 2)

end IsCalogeroSolution

/-- `tr L² = 2H`, the energy without a harmonic potential. -/
theorem trace_calogeroL_sq (g : ℝ) (q p : Fin N → ℝ) :
    (calogeroL g q p ^ 2).trace = 2 * calogeroEnergy g 0 q p := by
  have term : ∀ i j, calogeroL g q p i j * calogeroL g q p j i
      = (if i = j then (p i : ℂ) ^ 2 else 0) + (g : ℂ) ^ 2 * (((q i : ℂ) - q j)⁻¹) ^ 2 := by
    intro i j
    rcases eq_or_ne i j with rfl | h
    · simp [calogeroL, sq]
    · simp only [calogeroL, of_apply, ite_eq_right h, ite_eq_right h.symm, zero_add]
      rw [← neg_sub (q i : ℂ) (q j), inv_neg]
      linear_combination (-(g : ℂ) ^ 2 * (((q i : ℂ) - q j)⁻¹) ^ 2) * I_sq
  simp only [Matrix.trace, diag_apply, sq (calogeroL g q p), Matrix.mul_apply, term,
    sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum]
  simp only [calogeroEnergy, calogeroPotential]
  push_cast
  ring

/-- Two particles that repel each other and are turned around at `t = 0`:
`q = ∓½ √(1 + 4 g² t²)`. -/
theorem isCalogeroSolution_two (g : ℝ) :
    IsCalogeroSolution g 0 (fun t => ![-(√(1 + 4 * g ^ 2 * t ^ 2) / 2),
        √(1 + 4 * g ^ 2 * t ^ 2) / 2])
      (fun t => ![-(2 * g ^ 2 * t / √(1 + 4 * g ^ 2 * t ^ 2)),
        2 * g ^ 2 * t / √(1 + 4 * g ^ 2 * t ^ 2)]) := by
  have pos : ∀ t : ℝ, 0 < 1 + 4 * g ^ 2 * t ^ 2 := fun t => by positivity
  have s0 : ∀ t : ℝ, 0 < √(1 + 4 * g ^ 2 * t ^ 2) := fun t => Real.sqrt_pos.2 (pos t)
  have dx : ∀ t : ℝ, HasDerivAt (fun t => √(1 + 4 * g ^ 2 * t ^ 2) / 2)
      (2 * g ^ 2 * t / √(1 + 4 * g ^ 2 * t ^ 2)) t := fun t => by
    have h := ((((hasDerivAt_pow 2 t).const_mul (4 * g ^ 2)).const_add 1).sqrt
      (pos t).ne').div_const 2
    refine h.congr_deriv ?_
    have := (s0 t).ne'
    push_cast
    field_simp
    ring
  have dv : ∀ t : ℝ, HasDerivAt (fun t => 2 * g ^ 2 * t / √(1 + 4 * g ^ 2 * t ^ 2))
      (2 * g ^ 2 * ((√(1 + 4 * g ^ 2 * t ^ 2))⁻¹) ^ 3) t := fun t => by
    have h := ((hasDerivAt_id t).const_mul (2 * g ^ 2)).fun_div ((dx t).mul_const 2) (by
      have := (s0 t).ne'
      positivity)
    simp only [id_eq, div_mul_cancel₀ _ (two_ne_zero' ℝ), mul_one] at h
    refine h.congr_deriv ?_
    have := (s0 t).ne'
    have hs := Real.sq_sqrt (pos t).le
    generalize √(1 + 4 * g ^ 2 * t ^ 2) = S at *
    field_simp
    linear_combination g ^ 2 * hs
  refine ⟨fun t i j hij => ?_, fun t i => ?_, fun t i => ?_⟩
  · have := s0 t
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  · fin_cases i
    · exact (dx t).fun_neg
    · exact dx t
  · have e : √(1 + 4 * g ^ 2 * t ^ 2) / 2 + √(1 + 4 * g ^ 2 * t ^ 2) / 2
        = √(1 + 4 * g ^ 2 * t ^ 2) := add_halves _
    have e' : -(√(1 + 4 * g ^ 2 * t ^ 2) / 2) - √(1 + 4 * g ^ 2 * t ^ 2) / 2
        = -√(1 + 4 * g ^ 2 * t ^ 2) := by ring
    have e'' : √(1 + 4 * g ^ 2 * t ^ 2) / 2 - -(√(1 + 4 * g ^ 2 * t ^ 2) / 2)
        = √(1 + 4 * g ^ 2 * t ^ 2) := by ring
    fin_cases i
    · refine (dv t).fun_neg.congr_deriv ?_
      simp only [Fin.zero_eta, Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one,
        sub_self, _root_.inv_zero, e', inv_neg]
      ring
    · refine (dv t).congr_deriv ?_
      simp only [Fin.mk_one, Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one,
        sub_self, _root_.inv_zero, e'']
      ring

end PhysicsMath.ClassicalMechanics.Integrable
