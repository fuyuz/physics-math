module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PhysicsMath.Mathematics.SigmaDot
public import PhysicsMath.CondensedMatter.Altermagnets.SpinSymmetry

/-!
# An altermagnet with two sublattices

The minimal model of Roig et al.: two sites per cell with opposite moments,

`H_s(k) = ε₀(k) + t_x(k) τ_x + (t_z(k) + s J) τ_z`, `s = ±1`,

where `τ` are the Pauli matrices of the sublattice, `J` is the exchange field of the order,
`t_x` the hopping between the sublattices and `t_z` the difference of the hoppings inside them.
The levels are `ε₀ ± √(t_x² + (t_z + sJ)²)`, so the spins are split exactly where
`t_z(k) J ≠ 0`: both the order and hoppings that distinguish the sublattices are needed.

On the square lattice `t_x = -4t cos(k_x/2) cos(k_y/2)`, `t_z = -2t_d (cos k_x - cos k_y)`,
`ε₀ = -2t' (cos k_x + cos k_y)`. The rotation by `π/2` exchanges the sublattices (with `τ_x`),
so the splitting is a d-wave. The nodal **lines** `k_y ≡ ±k_x` are not explained by the rotation,
which fixes only the points `Γ` and `M` modulo `2π`; they come from the two diagonal mirrors,
which exchange the sublattices in the same way. `t_x` has the period `2π` only up to the sign,
which is a change of gauge: the levels are periodic.

## Physical assumptions
Inputs that describe the system: the Hamiltonian above, with a collinear order and no spin-orbit
coupling; `ε₀`, `t_x`, `t_z`, `J` are given.

## Main definitions
- `sublatticeBlock e a b J`, `blockFamily ε₀ tx tz J`
- `hopX`, `hopZ`, `hopDiag`: the hoppings of the square lattice; `rotQuarter`, `mirrorDiag`
- `squareZone`: the zone `[-π, π]²`

## Main results
- `level_blockFamily`: **the levels `ε₀ ± √(t_x² + (t_z + sJ)²)`**
- `splitting_blockFamily_eq_zero_iff`: **split exactly if `t_z J ≠ 0`**
- `square_rotation`, `square_mirror`: the symmetries that exchange the spins
- `square_splitting_rotQuarter`: the d-wave changes sign under the rotation
- `square_splitting_eq_zero_iff`: **the nodal lines are `k_y ≡ ±k_x`**
- `tendsto_square_splitting_div`: near `Γ` the splitting is `±2 t_d J/√(16t² + J²)`
  times `k_x² - k_y²`, with opposite signs in the two bands
- `isGreatest_abs_square_splitting`: the largest splitting is `2 min(|J|, 4|t_d|)`
- `square_integral_sum_level_eq`: **no total moment**

## References
- M. Roig, A. Kreisel, Y. Yu, B. M. Andersen, D. F. Agterberg, *Minimal models for
  altermagnetism*, Phys. Rev. B **110**, 144412 (2024)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Altermagnets

open Matrix MeasureTheory Polynomial Set Filter Real
open PhysicsMath.Mathematics
open scoped Topology

/-- The Bloch Hamiltonian of one spin, `e + a τ_x + (b + J) τ_z`. -/
noncomputable def sublatticeBlock (e a b J : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (e : ℂ) • 1 + sigmaDot ![a, 0, b + J]

theorem isHermitian_sublatticeBlock (e a b J : ℝ) : (sublatticeBlock e a b J).IsHermitian :=
  (isHermitian_one.smul (Complex.conj_ofReal e)).add (isHermitian_sigmaDot _)

theorem sublatticeBlock_eq_of (e a b J : ℝ) :
    sublatticeBlock e a b J = !![(e : ℂ) + (b + J), (a : ℂ); (a : ℂ), (e : ℂ) - (b + J)] := by
  rw [sublatticeBlock, sigmaDot_eq_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg, add_comm]

theorem charpoly_sublatticeBlock (e a b J : ℝ) :
    (sublatticeBlock e a b J).charpoly
      = (X - C ((e + √(a ^ 2 + (b + J) ^ 2) : ℝ) : ℂ))
        * (X - C ((e - √(a ^ 2 + (b + J) ^ 2) : ℝ) : ℂ)) := by
  have hr : ((√(a ^ 2 + (b + J) ^ 2) : ℝ) : ℂ) ^ 2 = (a : ℂ) ^ 2 + (b + J) ^ 2 := by
    rw [← Complex.ofReal_pow, sq_sqrt (by positivity)]
    push_cast
    ring
  have ht : (sublatticeBlock e a b J).trace = (e : ℂ) + e := by
    rw [sublatticeBlock_eq_of, trace_fin_two_of]
    ring
  have hd : (sublatticeBlock e a b J).det
      = (e : ℂ) ^ 2 - ((a : ℂ) ^ 2 + (b + J) ^ 2) := by
    rw [sublatticeBlock_eq_of, det_fin_two_of]
    ring
  rw [charpoly_fin_two, ht, hd, ← hr]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, map_add, map_sub, map_pow]
  ring

/-- The two levels of a block, from above. -/
theorem eigenvalues₀_sublatticeBlock (e a b J : ℝ) (i : Fin (Fintype.card (Fin 2))) :
    (isHermitian_sublatticeBlock e a b J).eigenvalues₀ i
      = e + if i.val = 0 then √(a ^ 2 + (b + J) ^ 2) else -√(a ^ 2 + (b + J) ^ 2) := by
  set r := √(a ^ 2 + (b + J) ^ 2) with hr
  have h := (isHermitian_sublatticeBlock e a b J).sort_roots_charpoly_eq_eigenvalues₀
  have hroots : (sublatticeBlock e a b J).charpoly.roots
      = {((e + r : ℝ) : ℂ), ((e - r : ℝ) : ℂ)} := by
    rw [charpoly_sublatticeBlock, ← hr,
      roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C,
      roots_X_sub_C]
    rfl
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have hsort : Multiset.sort {e + r, e - r} (· ≥ ·) = [e + r, e - r] := by
    rw [Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (fun x hx => by
      rw [Multiset.mem_singleton.1 hx]
      linarith), Multiset.sort_singleton]
  rw [hroots] at h
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    RCLike.re_to_complex, Complex.ofReal_re] at h
  rw [← Multiset.insert_eq_cons, hsort] at h
  have hi : i.val < 2 := i.isLt
  have := List.getElem_of_eq h (i := i.val) (by simpa using hi)
  rw [List.getElem_ofFn] at this
  rw [← this]
  obtain ⟨n, hn⟩ := i
  match n, hn with
  | 0, _ => rfl
  | 1, _ => exact sub_eq_add_neg e r

variable {K : Type*} {ε₀ tx tz : K → ℝ} {J : ℝ}

/-- The Hamiltonian of the spin with the exchange field `J` at every momentum. The spin up has
`J`, the spin down `-J`. -/
noncomputable def blockFamily (ε₀ tx tz : K → ℝ) (J : ℝ) (k : K) : Matrix (Fin 2) (Fin 2) ℂ :=
  sublatticeBlock (ε₀ k) (tx k) (tz k) J

theorem isHermitian_blockFamily (ε₀ tx tz : K → ℝ) (J : ℝ) (k : K) :
    (blockFamily ε₀ tx tz J k).IsHermitian :=
  isHermitian_sublatticeBlock _ _ _ _

/-- **The levels** are `ε₀ ± √(t_x² + (t_z + J)²)`. -/
theorem level_blockFamily (k : K) (i : Fin (Fintype.card (Fin 2))) :
    level (isHermitian_blockFamily ε₀ tx tz J) k i
      = ε₀ k + if i.val = 0 then √(tx k ^ 2 + (tz k + J) ^ 2)
        else -√(tx k ^ 2 + (tz k + J) ^ 2) :=
  eigenvalues₀_sublatticeBlock _ _ _ _ i

/-- The splitting of the upper band is the difference of the two square roots, that of the lower
band is its negative. -/
theorem splitting_blockFamily (k : K) (i : Fin (Fintype.card (Fin 2))) :
    splitting (isHermitian_blockFamily ε₀ tx tz J) (isHermitian_blockFamily ε₀ tx tz (-J)) k i
      = (if i.val = 0 then 1 else -1)
        * (√(tx k ^ 2 + (tz k + J) ^ 2) - √(tx k ^ 2 + (tz k - J) ^ 2)) := by
  rw [splitting, level_blockFamily, level_blockFamily, ← sub_eq_add_neg (tz k)]
  split_ifs <;> ring

private theorem sqrt_sub_sqrt_eq_zero_iff (a b J : ℝ) :
    √(a ^ 2 + (b + J) ^ 2) - √(a ^ 2 + (b - J) ^ 2) = 0 ↔ b * J = 0 := by
  rw [sub_eq_zero, sqrt_inj (by positivity) (by positivity)]
  constructor <;> intro h
  · linear_combination (1 / 4 : ℝ) * h
  · linear_combination 4 * h

/-- **The levels are split exactly if `t_z J ≠ 0`.** -/
theorem splitting_blockFamily_eq_zero_iff (k : K) (i : Fin (Fintype.card (Fin 2))) :
    splitting (isHermitian_blockFamily ε₀ tx tz J) (isHermitian_blockFamily ε₀ tx tz (-J)) k i = 0
      ↔ tz k * J = 0 := by
  rw [splitting_blockFamily, mul_eq_zero, or_iff_right (by split_ifs <;> norm_num),
    sqrt_sub_sqrt_eq_zero_iff]

/-- A symmetry `g` of the crystal with `t_z(g k) = -t_z(k)`, `t_x(g k) = t_x(k)` exchanges the
two spins, with the exchange `τ_x` of the sublattices. -/
theorem blockFamily_neg_eq_conj (g : K → K) (h0 : ∀ k, ε₀ (g k) = ε₀ k)
    (hx : ∀ k, tx (g k) = tx k) (hz : ∀ k, tz (g k) = -tz k) (k : K) :
    blockFamily ε₀ tx tz (-J) k
      = pauliSigma 0 * blockFamily ε₀ tx tz J (g k) * star (pauliSigma 0) := by
  rw [blockFamily, blockFamily, h0, hx, hz, star_eq_conjTranspose, conjTranspose_pauliSigma,
    sublatticeBlock_eq_of, sublatticeBlock_eq_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliSigma, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The matrix `τ_x` as a unitary. -/
noncomputable def sublatticeExchange : unitaryGroup (Fin 2) ℂ :=
  ⟨pauliSigma 0, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_pauliSigma,
      pauliSigma_mul_self]⟩

/-! ### The square lattice -/

/-- The hopping between the sublattices, `-4t cos(k_x/2) cos(k_y/2)`. -/
noncomputable def hopX (t : ℝ) (k : Fin 2 → ℝ) : ℝ := -4 * t * cos (k 0 / 2) * cos (k 1 / 2)

/-- The difference of the hoppings inside the sublattices, `-2t_d (cos k_x - cos k_y)`. -/
noncomputable def hopZ (td : ℝ) (k : Fin 2 → ℝ) : ℝ := -2 * td * (cos (k 0) - cos (k 1))

/-- The part of the hoppings that is the same for both, `-2t' (cos k_x + cos k_y)`. -/
noncomputable def hopDiag (t' : ℝ) (k : Fin 2 → ℝ) : ℝ := -2 * t' * (cos (k 0) + cos (k 1))

/-- The rotation by `π/2`. -/
def rotQuarter (k : Fin 2 → ℝ) : Fin 2 → ℝ := ![-k 1, k 0]

/-- The mirror in the diagonal. -/
def mirrorDiag (k : Fin 2 → ℝ) : Fin 2 → ℝ := ![k 1, k 0]

variable {t td t' : ℝ}

/-- The Hamiltonians of the square lattice. -/
noncomputable abbrev squareBlock (t td t' J : ℝ) : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ :=
  blockFamily (hopDiag t') (hopX t) (hopZ td) J

/-- The Hermiticity of `squareBlock`. -/
theorem isHermitian_squareBlock (t td t' J : ℝ) :
    ∀ k, (squareBlock t td t' J k).IsHermitian :=
  isHermitian_blockFamily _ _ _ _

/-- The splitting of the square lattice. -/
noncomputable abbrev squareSplitting (t td t' J : ℝ) (k : Fin 2 → ℝ)
    (i : Fin (Fintype.card (Fin 2))) : ℝ :=
  splitting (isHermitian_squareBlock t td t' J) (isHermitian_squareBlock t td t' (-J)) k i

/-- **The rotation by `π/2` exchanges the spins.** -/
theorem square_rotation (k : Fin 2 → ℝ) :
    squareBlock t td t' (-J) k
      = (sublatticeExchange : Matrix (Fin 2) (Fin 2) ℂ) * squareBlock t td t' J (rotQuarter k)
        * star (sublatticeExchange : Matrix (Fin 2) (Fin 2) ℂ) :=
  blockFamily_neg_eq_conj rotQuarter
    (fun k => by simp [hopDiag, rotQuarter, add_comm])
    (fun k => by simp [hopX, rotQuarter, neg_div, mul_right_comm])
    (fun k => by simp [hopZ, rotQuarter]; ring) k

/-- **The diagonal mirror exchanges the spins.** -/
theorem square_mirror (k : Fin 2 → ℝ) :
    squareBlock t td t' (-J) k
      = (sublatticeExchange : Matrix (Fin 2) (Fin 2) ℂ) * squareBlock t td t' J (mirrorDiag k)
        * star (sublatticeExchange : Matrix (Fin 2) (Fin 2) ℂ) :=
  blockFamily_neg_eq_conj mirrorDiag
    (fun k => by simp [hopDiag, mirrorDiag, add_comm])
    (fun k => by simp [hopX, mirrorDiag, mul_right_comm])
    (fun k => by simp [hopZ, mirrorDiag]; ring) k

/-- **The d-wave**: the splitting changes its sign under the rotation by `π/2`. -/
theorem square_splitting_rotQuarter (k : Fin 2 → ℝ) (i : Fin (Fintype.card (Fin 2))) :
    squareSplitting t td t' J (rotQuarter k) i = -squareSplitting t td t' J k i := by
  refine splitting_rotation (hu := isHermitian_squareBlock t td t' J)
    (hd := isHermitian_squareBlock t td t' (-J)) square_rotation ?_ i
  have h : rotQuarter (rotQuarter k) = -k := by
    ext j
    fin_cases j <;> simp [rotQuarter]
  rw [h]
  simp [squareBlock, blockFamily, hopDiag, hopX, hopZ, neg_div]

/-- **The nodal lines** are exactly `k_y ≡ ±k_x` modulo `2π`. -/
theorem square_splitting_eq_zero_iff (htd : td ≠ 0) (hJ : J ≠ 0) (k : Fin 2 → ℝ)
    (i : Fin (Fintype.card (Fin 2))) :
    squareSplitting t td t' J k i = 0
      ↔ ∃ m : ℤ, k 1 = 2 * m * π + k 0 ∨ k 1 = 2 * m * π - k 0 := by
  rw [splitting_blockFamily_eq_zero_iff, mul_eq_zero, or_iff_left hJ, hopZ, mul_eq_zero,
    or_iff_right (mul_ne_zero (by norm_num) htd), sub_eq_zero, cos_eq_cos_iff]

private theorem mul_sinc (x : ℝ) : x * sinc x = sin x := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  · rw [sinc_of_ne_zero h, mul_div_cancel₀ _ h]

/-- `t_z = t_d (k_x² - k_y²)` times a factor that tends to one. -/
theorem hopZ_eq_mul_sinc (td : ℝ) (k : Fin 2 → ℝ) :
    hopZ td k = td * (k 0 ^ 2 - k 1 ^ 2)
      * (sinc ((k 0 + k 1) / 2) * sinc ((k 0 - k 1) / 2)) := by
  rw [hopZ, cos_sub_cos, ← mul_sinc ((k 0 + k 1) / 2), ← mul_sinc ((k 0 - k 1) / 2)]
  ring

/-- **Near `Γ`** the splitting divided by `k_x² - k_y²` tends to `2 t_d J/√(16t² + J²)` in the
upper band and to its negative in the lower band. -/
theorem tendsto_square_splitting_div (hJ : J ≠ 0) (i : Fin (Fintype.card (Fin 2))) :
    Tendsto (fun k => squareSplitting t td t' J k i / (k 0 ^ 2 - k 1 ^ 2))
      (𝓝[{k : Fin 2 → ℝ | k 0 ^ 2 ≠ k 1 ^ 2}] 0)
      (𝓝 ((if i.val = 0 then 1 else -1) * (2 * td * J / √(16 * t ^ 2 + J ^ 2)))) := by
  set s : ℝ := if i.val = 0 then 1 else -1
  set S : (Fin 2 → ℝ) → ℝ := fun k => sinc ((k 0 + k 1) / 2) * sinc ((k 0 - k 1) / 2)
  set N : (Fin 2 → ℝ) → ℝ := fun k =>
    √(hopX t k ^ 2 + (hopZ td k + J) ^ 2) + √(hopX t k ^ 2 + (hopZ td k - J) ^ 2)
  have cS : Continuous S := by
    have := continuous_sinc
    fun_prop
  have cN : Continuous N := by
    unfold N hopX hopZ
    fun_prop
  have hpos : 0 < √(16 * t ^ 2 + J ^ 2) := sqrt_pos.2 (by positivity)
  have N0 : N 0 = 2 * √(16 * t ^ 2 + J ^ 2) := by
    have e : (-(4 * t)) ^ 2 + (-J) ^ 2 = 16 * t ^ 2 + J ^ 2 := by ring
    simp [N, hopX, hopZ, two_mul]
    rw [← e]
    simp
  have hNpos : ∀ k, 0 < N k := by
    intro k
    refine lt_of_le_of_ne (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) fun h => hJ ?_
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sqrt_nonneg _) (sqrt_nonneg _)).1 h.symm
    rw [sqrt_eq_zero (by positivity),
      add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)] at h1 h2
    have a := pow_eq_zero_iff two_ne_zero |>.1 h1.2
    have b := pow_eq_zero_iff two_ne_zero |>.1 h2.2
    linarith
  have lim : Tendsto (fun k => s * (4 * td * J * S k / N k)) (𝓝 0)
      (𝓝 (s * (4 * td * J * S 0 / N 0))) :=
    ((((cS.tendsto 0).const_mul _).div (cN.tendsto 0) (hNpos 0).ne').const_mul s)
  have val : s * (4 * td * J * S 0 / N 0) = s * (2 * td * J / √(16 * t ^ 2 + J ^ 2)) := by
    have S0 : S 0 = 1 := by simp [S]
    rw [S0, N0]
    field_simp
    ring
  rw [val] at lim
  refine (lim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk' : k 0 ^ 2 - k 1 ^ 2 ≠ 0 := sub_ne_zero.2 hk
  have diff : √(hopX t k ^ 2 + (hopZ td k + J) ^ 2) - √(hopX t k ^ 2 + (hopZ td k - J) ^ 2)
      = 4 * hopZ td k * J / N k := by
    rw [eq_div_iff (hNpos k).ne']
    simp only [N]
    linear_combination sq_sqrt (add_nonneg (sq_nonneg (hopX t k)) (sq_nonneg (hopZ td k + J)))
      - sq_sqrt (add_nonneg (sq_nonneg (hopX t k)) (sq_nonneg (hopZ td k - J)))
  rw [squareSplitting, splitting_blockFamily, diff, hopZ_eq_mul_sinc]
  simp only [s, S]
  field_simp

private theorem abs_sqrt_sub_sqrt_le (a b c : ℝ) :
    |√(a ^ 2 + b ^ 2) - √(a ^ 2 + c ^ 2)| ≤ |b - c| := by
  have h : ∀ y : ℝ, ‖(a : ℂ) + y * Complex.I‖ = √(a ^ 2 + y ^ 2) := fun y =>
    Complex.norm_add_mul_I a y
  rw [← h, ← h]
  refine (abs_norm_sub_norm_le _ _).trans_eq ?_
  rw [add_sub_add_left_eq_sub, ← sub_mul, norm_mul, Complex.norm_I, mul_one,
    ← Complex.ofReal_sub, Complex.norm_real, norm_eq_abs]

/-- The splitting is at most twice the exchange field and twice `|t_z|`. -/
theorem abs_sqrt_sub_sqrt_le_two_mul_min (a b J : ℝ) :
    |√(a ^ 2 + (b + J) ^ 2) - √(a ^ 2 + (b - J) ^ 2)| ≤ 2 * min |J| |b| := by
  rw [mul_min_of_nonneg _ _ zero_le_two, ← abs_two, ← abs_mul, ← abs_mul]
  refine le_min ((abs_sqrt_sub_sqrt_le a _ _).trans_eq (by ring_nf)) ?_
  have e : (b - J) ^ 2 = (J - b) ^ 2 := by ring
  rw [e, add_comm b J]
  exact (abs_sqrt_sub_sqrt_le a _ _).trans_eq (by ring_nf)

private theorem abs_abs_add_sub_abs_sub (b J : ℝ) :
    |(|b + J| - |b - J|)| = 2 * min |J| |b| := by
  have key : |(|b| + |J|) - abs (|b| - |J|)| = 2 * min |J| |b| := by
    rcases le_total |J| |b| with h | h
    · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.2 h),
        abs_of_nonneg (by linarith [abs_nonneg J])]
      ring
    · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.2 h),
        abs_of_nonneg (by linarith [abs_nonneg b])]
      ring
  have cases : (|b + J| = |b| + |J| ∧ |b - J| = abs (|b| - |J|))
      ∨ (|b - J| = |b| + |J| ∧ |b + J| = abs (|b| - |J|)) := by
    rcases le_total 0 b with hb | hb <;> rcases le_total 0 J with hJ | hJ
    · left
      rw [abs_of_nonneg hb, abs_of_nonneg hJ, abs_of_nonneg (add_nonneg hb hJ)]
      exact ⟨rfl, rfl⟩
    · right
      rw [abs_of_nonneg hb, abs_of_nonpos hJ, abs_of_nonneg (by linarith : 0 ≤ b - J),
        sub_neg_eq_add, ← sub_eq_add_neg]
      exact ⟨rfl, rfl⟩
    · right
      rw [abs_of_nonpos hb, abs_of_nonneg hJ, abs_of_nonpos (by linarith : b - J ≤ 0),
        neg_sub, neg_add_eq_sub]
      exact ⟨rfl, by rw [← neg_add', abs_neg]⟩
    · left
      rw [abs_of_nonpos hb, abs_of_nonpos hJ, abs_of_nonpos (add_nonpos hb hJ), neg_add,
        neg_sub_neg, abs_sub_comm J]
      exact ⟨rfl, rfl⟩
  rcases cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, key]
  · rw [h1, h2, abs_sub_comm, key]

/-- **The largest splitting** of either band in the zone is `2 min(|J|, 4|t_d|)`; it is reached at
`k = (π, 0)`. -/
theorem isGreatest_abs_square_splitting (i : Fin (Fintype.card (Fin 2))) :
    IsGreatest (range fun k => |squareSplitting t td t' J k i|) (2 * min |J| (4 * |td|)) := by
  have h4 : |4 * td| = 4 * |td| := by rw [abs_mul, Nat.abs_ofNat]
  have habs : ∀ k, |squareSplitting t td t' J k i|
      = |√(hopX t k ^ 2 + (hopZ td k + J) ^ 2) - √(hopX t k ^ 2 + (hopZ td k - J) ^ 2)| := by
    intro k
    rw [squareSplitting, splitting_blockFamily, abs_mul]
    split_ifs <;> simp
  constructor
  · refine ⟨![π, 0], ?_⟩
    have hx : hopX t ![π, 0] = 0 := by simp [hopX]
    have hz : hopZ td ![π, 0] = 4 * td := by
      simp [hopZ]
      ring
    dsimp only
    rw [habs, hx, hz, zero_pow two_ne_zero, zero_add, zero_add, sqrt_sq_eq_abs, sqrt_sq_eq_abs,
      ← h4]
    exact abs_abs_add_sub_abs_sub _ _
  · rintro _ ⟨k, rfl⟩
    dsimp only
    rw [habs]
    refine (abs_sqrt_sub_sqrt_le_two_mul_min _ _ _).trans ?_
    refine mul_le_mul_of_nonneg_left (min_le_min_left _ ?_) zero_le_two
    have hc : |cos (k 0) - cos (k 1)| ≤ 2 := by
      have := abs_sub (cos (k 0)) (cos (k 1))
      linarith [abs_cos_le_one (k 0), abs_cos_le_one (k 1)]
    rw [hopZ, abs_mul, abs_mul, abs_neg, abs_two]
    linarith [mul_le_mul_of_nonneg_left hc (abs_nonneg td)]

/-! ### The zone and the total moment -/

/-- The zone `[-π, π]²` of the square lattice. -/
noncomputable def squareZone : Set (Fin 2 → ℝ) := univ.pi fun _ => Icc (-π) π

/-- The rotation by `π/2` as a measurable equivalence. -/
def rotQuarterEquiv : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) where
  toFun := rotQuarter
  invFun k := ![k 1, -k 0]
  left_inv k := by
    ext j
    fin_cases j <;> simp [rotQuarter]
  right_inv k := by
    ext j
    fin_cases j <;> simp [rotQuarter]
  measurable_toFun := by
    refine measurable_pi_iff.2 fun j => ?_
    fin_cases j
    · exact (measurable_pi_apply 1).neg
    · exact measurable_pi_apply 0
  measurable_invFun := by
    refine measurable_pi_iff.2 fun j => ?_
    fin_cases j
    · exact measurable_pi_apply 1
    · exact (measurable_pi_apply 0).neg

theorem measurePreserving_rotQuarter : MeasurePreserving rotQuarter volume volume := by
  have h : rotQuarter = mulVecLin !![(0 : ℝ), -1; 1, 0] := by
    ext k j
    fin_cases j <;> simp [rotQuarter, mulVec, dotProduct, Fin.sum_univ_two]
  have hdet : det !![(0 : ℝ), -1; 1, 0] = 1 := by simp [det_fin_two_of]
  refine ⟨rotQuarterEquiv.measurable, ?_⟩
  rw [h, Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hdet]; exact one_ne_zero), hdet,
    inv_one, abs_one, ENNReal.ofReal_one, one_smul]

theorem measurePreserving_rotQuarter_zone :
    MeasurePreserving rotQuarterEquiv (volume.restrict squareZone)
      (volume.restrict squareZone) := by
  have hz : rotQuarter ⁻¹' squareZone = squareZone := by
    ext k
    have hneg : -k 1 ∈ Icc (-π) π ↔ k 1 ∈ Icc (-π) π := by
      simp only [mem_Icc, neg_le_neg_iff, neg_le]
      exact and_comm
    simp only [mem_preimage, squareZone, mem_univ_pi, Fin.forall_fin_two, rotQuarter,
      cons_val_zero, cons_val_one, cons_val_fin_one, hneg]
    exact and_comm
  have h := measurePreserving_rotQuarter.restrict_preimage
    (s := squareZone) (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
  rwa [hz] at h

/-- **No total moment**: for every function of the energy both spins have the same integral over
the zone of the sum over the bands, for a Fermi function the same number of electrons. -/
theorem square_integral_sum_level_eq (f : ℝ → ℝ) :
    ∫ k in squareZone, ∑ i, f (level (isHermitian_squareBlock t td t' (-J)) k i)
      = ∫ k in squareZone, ∑ i, f (level (isHermitian_squareBlock t td t' J) k i) :=
  integral_sum_level_eq (hu := isHermitian_squareBlock t td t' J)
    (hd := isHermitian_squareBlock t td t' (-J)) square_rotation rotQuarterEquiv rfl
    measurePreserving_rotQuarter_zone f

end PhysicsMath.CondensedMatter.Altermagnets
