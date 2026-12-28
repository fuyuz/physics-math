module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import PhysicsMath.CondensedMatter.Electrons.Bloch
public import PhysicsMath.CondensedMatter.QuantumSpins.Bogoliubov
public import PhysicsMath.CondensedMatter.QuantumSpins.Heisenberg

/-!
# Spins on a torus: the operators of Mermin and Wagner

Spins `s = n/2` on the torus `(ℤ/L)^d` with the Heisenberg interaction `∑ J_xy S_x · S_y` in a
field `h σ_x` along the `z` axis, the Fourier transforms of the spin components, and their
commutators, which `MerminWagner` puts into Bogoliubov's inequality.

## Physical assumptions
None beyond the postulates of quantum mechanics. The Hamiltonian describes the system.

## Main definitions
- `fieldHeisenberg n J h σ`: `∑ J_xy S_x · S_y - h ∑ σ_x S_x^z`
- `momentumSq k`: `|k|²` of the wave vector `2πk/L`, `k` in the first Brillouin zone
- `waveX n k`, `waveY n σ k`: `∑ e^{ikx} S_x^x` and `∑ σ_x e^{-ikx} S_x^y`
- `doubleCommutator n C M`: `[[C, M], C†]`

## Main results
- `wave_commutator`, `sum_wave_anticommutator`, `doubleCommutator_fieldHeisenberg`

## References
- N. D. Mermin, H. Wagner, Phys. Rev. Lett. 17, 1133 (1966)
- H. Tasaki, *Physics and Mathematics of Quantum Many-Body Systems* (2020), ch. 4
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder ComplexConjugate

namespace PhysicsMath.CondensedMatter.QuantumSpins

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.CondensedMatter.LatticeVibrations
  PhysicsMath.CondensedMatter.Electrons

variable {d L : ℕ} [NeZero L] (n : ℕ) (J : Site d L → Site d L → ℝ) (h : ℝ) (σ : Site d L → ℝ)

/-! ### The model -/

/-- The Heisenberg Hamiltonian in the field `h σ_x` along the `z` axis. -/
noncomputable def fieldHeisenberg : SpinOp (Site d L) n :=
  heisenberg n J - (h : ℂ) • ∑ x, (σ x : ℂ) • spin n x 2

/-- The Hamiltonian is Hermitian. -/
theorem isHermitian_fieldHeisenberg : (fieldHeisenberg n J h σ).IsHermitian := by
  change (fieldHeisenberg n J h σ)ᴴ = fieldHeisenberg n J h σ
  simp only [fieldHeisenberg, conjTranspose_sub, (isHermitian_heisenberg n J).eq,
    conjTranspose_smul, conjTranspose_sum, (isHermitian_spin n _ _).eq, Complex.star_def,
    Complex.conj_ofReal]

/-- The square of the wave vector `2πk/L`, with `k` in the first Brillouin zone. -/
noncomputable def momentumSq (k : Site d L) : ℝ :=
  (2 * Real.pi / L) ^ 2 * ∑ i, ((k i).valMinAbs : ℝ) ^ 2

omit [NeZero L] in
/-- `|k|²` is not negative. -/
theorem momentumSq_nonneg (k : Site d L) : 0 ≤ momentumSq k :=
  mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

/-! ### Plane waves -/

/-- A plane wave is a phase. -/
theorem norm_planeWave (k x : Site d L) : ‖planeWave k x‖ = 1 := by
  rw [planeWave, ZMod.stdAddChar_apply, Circle.norm_coe]

/-- A plane wave times its complex conjugate is one. -/
theorem conj_mul_planeWave (k x : Site d L) :
    planeWave k x * conj (planeWave k x) = 1 := by
  rw [Complex.mul_conj', norm_planeWave, Complex.ofReal_one, one_pow]

/-- Two values of a plane wave differ by at most `|k| |y - x|`. -/
theorem norm_planeWave_sub_sq_le (k x y : Site d L) :
    ‖planeWave k x - planeWave k y‖ ^ 2
      ≤ momentumSq k * ∑ i, (((y - x) i).valMinAbs : ℝ) ^ 2 := by
  set r := y - x with hr
  set j : ℤ := ∑ i, (k i).valMinAbs * (r i).valMinAbs with hj
  have hy : planeWave k y = planeWave k x * planeWave k r := by
    rw [← planeWave_add, hr, add_sub_cancel]
  have hwave : planeWave k r
      = Complex.exp (Complex.I * ((2 * Real.pi / L * j : ℝ) : ℂ)) := by
    have hsum : ∑ i, k i * r i = (j : ZMod L) := by
      rw [hj, Int.cast_sum]
      exact sum_congr rfl fun i _ => by rw [Int.cast_mul, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
    rw [planeWave, hsum, ZMod.stdAddChar_coe]
    push_cast
    ring_nf
  have hnorm : ‖planeWave k x - planeWave k y‖ ≤ |2 * Real.pi / L * j| := by
    rw [hy, ← mul_one_sub, norm_mul, norm_planeWave, one_mul, norm_sub_rev, hwave,
      ← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
  rw [sq_abs, mul_pow, momentumSq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [hj, Int.cast_sum]
  simp only [Int.cast_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- The completeness of the plane waves. -/
theorem sum_sum_planeWave_smul {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (F : Site d L → Site d L → E) :
    ∑ k, ∑ x, ∑ y, (conj (planeWave k x) * planeWave k y) • F x y
      = (L : ℂ) ^ d • ∑ x, F x x := by
  have horth : ∀ x y : Site d L,
      ∑ k, conj (planeWave k x) * planeWave k y = if x = y then (L : ℂ) ^ d else 0 := by
    intro x y
    simp only [planeWave_comm _ x, planeWave_comm _ y, sum_conj_planeWave_mul]
  rw [sum_comm, smul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [← sum_smul, horth, ite_smul, zero_smul, sum_ite_eq, mem_univ, ite_true]

/-! ### The operators of Bogoliubov's inequality -/

/-- `∑ e^{ikx} S_x^x`. -/
noncomputable def waveX (k : Site d L) : SpinOp (Site d L) n :=
  ∑ x, planeWave k x • spin n x 0

/-- `∑ σ_x e^{-ikx} S_x^y`. -/
noncomputable def waveY (k : Site d L) : SpinOp (Site d L) n :=
  ∑ x, ((σ x : ℂ) * conj (planeWave k x)) • spin n x 1

/-- The adjoint of `waveX`. -/
theorem waveX_conjTranspose (k : Site d L) :
    (waveX n k)ᴴ = ∑ x, conj (planeWave k x) • spin n x 0 := by
  simp only [waveX, conjTranspose_sum, conjTranspose_smul, (isHermitian_spin n _ _).eq,
    Complex.star_def]

/-- The adjoint of `waveY`. -/
theorem waveY_conjTranspose (k : Site d L) :
    (waveY n σ k)ᴴ = ∑ x, ((σ x : ℂ) * planeWave k x) • spin n x 1 := by
  simp only [waveY, conjTranspose_sum, conjTranspose_smul, (isHermitian_spin n _ _).eq,
    Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_conj]

/-- `[C, A] = i ∑ σ_x S_x^z`. -/
theorem wave_commutator (k : Site d L) :
    waveX n k * waveY n σ k - waveY n σ k * waveX n k
      = Complex.I • ∑ x, (σ x : ℂ) • spin n x 2 := by
  have h1 : waveX n k * waveY n σ k - waveY n σ k * waveX n k
      = ∑ x, ∑ y, (planeWave k x * ((σ y : ℂ) * conj (planeWave k y)))
          • (spin n x 0 * spin n y 1 - spin n y 1 * spin n x 0) := by
    simp only [waveX, waveY, sum_mul_sum, smul_mul_smul_comm, smul_sub, sum_sub_distrib]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [mul_comm (planeWave k x)]
  rw [h1, smul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single x]
  · rw [spin_lie₀₁, mul_left_comm, conj_mul_planeWave, mul_one, smul_comm]
  · intro y _ hy
    rw [(spin_commute n hy.symm 0 1).eq, sub_self, smul_zero]
  · simp

/-- `∑_k (A A† + A† A) = 2 L^d ∑ σ_x² (S_x^y)²`. -/
theorem sum_wave_anticommutator :
    ∑ k, (waveY n σ k * (waveY n σ k)ᴴ + (waveY n σ k)ᴴ * waveY n σ k)
      = (L : ℂ) ^ d • ∑ x : Site d L, (2 * (σ x : ℂ) ^ 2) • (spin n x 1 * spin n x 1) := by
  have h1 : ∀ k : Site d L, waveY n σ k * (waveY n σ k)ᴴ + (waveY n σ k)ᴴ * waveY n σ k
      = ∑ x, ∑ y, (conj (planeWave k x) * planeWave k y) • (((σ x : ℂ) * σ y)
          • (spin n x 1 * spin n y 1 + spin n y 1 * spin n x 1)) := by
    intro k
    rw [waveY_conjTranspose, waveY]
    simp only [sum_mul_sum, smul_mul_smul_comm, smul_add, sum_add_distrib, smul_smul]
    congr 1
    · exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
        congr 1
        ring
    · rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
        congr 1
        ring
  simp only [h1, sum_sum_planeWave_smul]
  congr 1
  exact sum_congr rfl fun x _ => by
    rw [← two_smul ℂ (spin n x 1 * spin n x 1), smul_smul]
    congr 1
    ring

/-! ### The double commutator -/

/-- The double commutator `[[C, M], C†]`. -/
noncomputable def doubleCommutator (C M : SpinOp (Site d L) n) : SpinOp (Site d L) n :=
  (C * M - M * C) * Cᴴ - Cᴴ * (C * M - M * C)

/-- The exchange of two different sites. -/
theorem doubleCommutator_spinDot (k : Site d L) {x y : Site d L} (hxy : x ≠ y) :
    doubleCommutator n (waveX n k) (spinDot n x y)
      = -(((‖planeWave k x - planeWave k y‖ ^ 2 : ℝ) : ℂ)
        • (spin n x 1 * spin n y 1 + spin n x 2 * spin n y 2)) := by
  set D := spin n x 0 * spinDot n x y - spinDot n x y * spin n x 0 with hD
  have hout : ∀ z, z ≠ x → z ≠ y → ∀ a, Commute (spin n z a) (spinDot n x y) := fun z hx hy a =>
    Commute.sum_right _ _ _ fun b _ =>
      (spin_commute n hx a b).mul_right (spin_commute n hy a b)
  have hDy : spin n y 0 * spinDot n x y - spinDot n x y * spin n y 0 = -D := by
    have htot : ∑ z, (spin n z 0 * spinDot n x y - spinDot n x y * spin n z 0) = 0 := by
      rw [sum_sub_distrib, ← sum_mul, ← mul_sum, sub_eq_zero]
      exact (totalSpin_commute_spinDot n 0 x y).eq
    rw [sum_eq_add x y hxy (fun z _ hz => sub_eq_zero.2 (hout z hz.1 hz.2 0).eq)
      (by simp) (by simp)] at htot
    exact eq_neg_of_add_eq_zero_right htot
  have hC : waveX n k * spinDot n x y - spinDot n x y * waveX n k
      = (planeWave k x - planeWave k y) • D := by
    rw [waveX, sum_mul, mul_sum, ← sum_sub_distrib]
    simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    rw [sum_eq_add x y hxy
      (fun z _ hz => by rw [(hout z hz.1 hz.2 0).eq, sub_self, smul_zero]) (by simp) (by simp),
      hDy, ← hD, smul_neg, sub_smul, sub_eq_add_neg]
  -- the commutator `D` of `S_x^x` with `S_x · S_y`
  have c01 := spin_commute n hxy 0 1
  have c02 := spin_commute n hxy 0 2
  have hDval : D = Complex.I • (spin n x 2 * spin n y 1 - spin n x 1 * spin n y 2) := by
    have h0 : spin n x 0 * (spin n x 0 * spin n y 0)
        = spin n x 0 * spin n y 0 * spin n x 0 := by
      rw [mul_assoc (spin n x 0), ← (spin_commute n hxy 0 0).eq]
    have h1 : ∀ a, a ≠ 0 → spin n x 0 * (spin n x a * spin n y a)
        - spin n x a * spin n y a * spin n x 0
        = (spin n x 0 * spin n x a - spin n x a * spin n x 0) * spin n y a := fun a _ => by
      rw [sub_mul, mul_assoc (spin n x a) (spin n y a), ← (spin_commute n hxy 0 a).eq]
      simp only [mul_assoc]
    have h20 : spin n x 0 * spin n x 2 - spin n x 2 * spin n x 0
        = -(Complex.I • spin n x 1) := by rw [← spin_lie₂₀, neg_sub]
    rw [hD, spinDot, Fin.sum_univ_three]
    simp only [mul_add, add_mul]
    rw [h0, add_assoc, add_assoc, add_sub_add_left_eq_sub, add_sub_add_comm, h1 1 (by decide),
      h1 2 (by decide), spin_lie₀₁, h20]
    simp only [smul_mul_assoc, neg_mul, sub_eq_add_neg, smul_add, smul_neg]
  -- the commutators of `D` with the two spins
  have hcomm : ∀ (a b c : Fin 3) (u v : Site d L), u ≠ v →
      spin n u a * spin n v b * spin n v c - spin n v c * (spin n u a * spin n v b)
        = spin n u a * (spin n v b * spin n v c - spin n v c * spin n v b) := by
    intro a b c u v huv
    rw [mul_sub, ← mul_assoc (spin n v c), ← (spin_commute n huv a c).eq]
    simp only [mul_assoc]
  have hcomm' : ∀ (a b c : Fin 3) (u v : Site d L), u ≠ v →
      spin n u a * spin n v b * spin n u c - spin n u c * (spin n u a * spin n v b)
        = (spin n u a * spin n u c - spin n u c * spin n u a) * spin n v b := by
    intro a b c u v huv
    rw [sub_mul, mul_assoc (spin n u a) (spin n v b), ← (spin_commute n huv c b).eq]
    simp only [mul_assoc]
  have h10 : spin n x 1 * spin n x 0 - spin n x 0 * spin n x 1 = -(Complex.I • spin n x 2) := by
    rw [← spin_lie₀₁, neg_sub]
  have h10y : spin n y 1 * spin n y 0 - spin n y 0 * spin n y 1 = -(Complex.I • spin n y 2) := by
    rw [← spin_lie₀₁, neg_sub]
  have hx : D * spin n x 0 - spin n x 0 * D
      = -(spin n x 1 * spin n y 1 + spin n x 2 * spin n y 2) := by
    rw [hDval, smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul, mul_sub, sub_sub_sub_comm,
      hcomm' 2 1 0 x y hxy, hcomm' 1 2 0 x y hxy, spin_lie₂₀, h10]
    simp only [smul_mul_assoc, neg_mul, sub_neg_eq_add, smul_add, smul_smul, Complex.I_mul_I,
      neg_one_smul, neg_add]
  have hy : D * spin n y 0 - spin n y 0 * D
      = spin n x 1 * spin n y 1 + spin n x 2 * spin n y 2 := by
    rw [hDval, smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul, mul_sub, sub_sub_sub_comm,
      hcomm 2 1 0 x y hxy, hcomm 1 2 0 x y hxy, h10y, spin_lie₂₀]
    simp only [mul_smul_comm, mul_neg, smul_sub, smul_neg, smul_smul, Complex.I_mul_I,
      neg_one_smul, neg_neg, sub_neg_eq_add]
    abel
  have hDout : ∀ z, z ≠ x → z ≠ y → D * spin n z 0 - spin n z 0 * D = 0 := fun z h1 h2 => by
    have c : Commute (spin n z 0) D := by
      rw [hD]
      exact ((spin_commute n h1 0 0).mul_right (hout z h1 h2 0)).sub_right
        ((hout z h1 h2 0).mul_right (spin_commute n h1 0 0))
    rw [c.eq, sub_self]
  have hsum : D * (waveX n k)ᴴ - (waveX n k)ᴴ * D
      = -(conj (planeWave k x - planeWave k y)
        • (spin n x 1 * spin n y 1 + spin n x 2 * spin n y 2)) := by
    rw [waveX_conjTranspose, mul_sum, sum_mul, ← sum_sub_distrib]
    simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    rw [sum_eq_add x y hxy (fun z _ hz => by rw [hDout z hz.1 hz.2, smul_zero]) (by simp)
      (by simp), hx, hy, map_sub, sub_smul, smul_neg]
    abel
  rw [doubleCommutator, hC, smul_mul_assoc, mul_smul_comm, ← smul_sub, hsum, smul_neg, smul_smul,
    Complex.mul_conj', Complex.ofReal_pow]

/-- The field. -/
theorem doubleCommutator_spin (k z : Site d L) :
    doubleCommutator n (waveX n k) (spin n z 2) = -spin n z 2 := by
  have hC : waveX n k * spin n z 2 - spin n z 2 * waveX n k
      = planeWave k z • -(Complex.I • spin n z 1) := by
    rw [waveX, sum_mul, mul_sum, ← sum_sub_distrib]
    simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    rw [sum_eq_single z, ← spin_lie₂₀, neg_sub]
    · intro x _ hx
      rw [(spin_commute n hx 0 2).eq, sub_self, smul_zero]
    · simp
  have h10 : spin n z 1 * spin n z 0 - spin n z 0 * spin n z 1 = -(Complex.I • spin n z 2) := by
    rw [← spin_lie₀₁, neg_sub]
  have hsum : spin n z 1 * (waveX n k)ᴴ - (waveX n k)ᴴ * spin n z 1
      = conj (planeWave k z) • -(Complex.I • spin n z 2) := by
    rw [waveX_conjTranspose, mul_sum, sum_mul, ← sum_sub_distrib]
    simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    rw [sum_eq_single z, h10]
    · intro x _ hx
      rw [(spin_commute n hx 0 1).eq, sub_self, smul_zero]
    · simp
  rw [doubleCommutator, hC, smul_mul_assoc, mul_smul_comm, ← smul_sub, neg_mul, mul_neg,
    sub_neg_eq_add, neg_add_eq_sub, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    ← neg_sub (spin n z 1 * _), hsum]
  simp only [smul_neg, neg_neg, smul_smul]
  rw [mul_left_comm Complex.I, ← mul_assoc (planeWave k z), conj_mul_planeWave, one_mul,
    Complex.I_mul_I, neg_one_smul]

/-- `[[C, H], C†]` for the whole Hamiltonian. -/
theorem doubleCommutator_fieldHeisenberg (k : Site d L) :
    doubleCommutator n (waveX n k) (fieldHeisenberg n J h σ)
      = ∑ x, ∑ y, (J x y : ℂ) • doubleCommutator n (waveX n k) (spinDot n x y)
        + (h : ℂ) • ∑ x, (σ x : ℂ) • spin n x 2 := by
  have hadd : ∀ C M N, doubleCommutator (d := d) (L := L) n C (M - N)
      = doubleCommutator n C M - doubleCommutator n C N := fun C M N => by
    simp only [doubleCommutator, mul_sub, sub_mul]
    abel
  have hsmul : ∀ (a : ℂ) C M, doubleCommutator (d := d) (L := L) n C (a • M)
      = a • doubleCommutator n C M := fun a C M => by
    simp only [doubleCommutator, mul_smul_comm, smul_mul_assoc, ← smul_sub]
  have hsum : ∀ C (F : Site d L → SpinOp (Site d L) n),
      doubleCommutator n C (∑ x, F x) = ∑ x, doubleCommutator n C (F x) := fun C F => by
    simp only [doubleCommutator, mul_sum, sum_mul, ← sum_sub_distrib]
  simp only [fieldHeisenberg, heisenberg, hadd, hsmul, hsum, doubleCommutator_spin, smul_neg,
    sum_neg_distrib, sub_neg_eq_add]

end PhysicsMath.CondensedMatter.QuantumSpins
