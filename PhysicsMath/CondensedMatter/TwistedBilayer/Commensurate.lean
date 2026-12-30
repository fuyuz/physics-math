module

public import Mathlib.Analysis.Real.Pi.Irrational
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Twisted layers: when is the pattern periodic?

The atoms of one layer form the triangular lattice `Λ = ℤ + ℤζ`, `ζ = e^{iπ/3}`, in the complex
plane; a second layer is turned by `R = e^{iθ}`. The two have a common period exactly if
`R ∈ ℚ(ζ)`: otherwise `Λ ∩ RΛ = {0}`. For integers `m, n` the number
`R = (m + nζ)/(n + mζ)` is such a rotation, with `cos θ = (m² + 4mn + n²)/(2 (m² + mn + n²))`.
For coprime `m, n` with `3 ∤ m - n` the common lattice has the index `m² + mn + n²` in `Λ`, the
number of atoms of one sublattice of one layer in the cell of the pattern (and in general at most
this index). For `θ = 30°` there is no common period: the two layers form a quasicrystal.

For any angle the differences `G - RG` of the reciprocal vectors have the length
`2 |G| |sin (θ/2)|`, and a wave with such a wave vector has the periods `z / (1 - R̄)`, `z ∈ Λ`,
of the length `|z| / (2 |sin (θ/2)|)`: the moiré pattern.

## Physical assumptions
None beyond the description of the system: two rigid triangular lattices, turned about a common
lattice point. No relaxation of the atoms.

## Main definitions
- `triLattice`, `commonLattice R`, `IsEisensteinRational R`, `moireRotation m n`

## Main results
- `commonLattice_eq_bot`, `exists_linearIndependent_commonLattice_iff`: **periodic exactly for
  `R ∈ ℚ(ζ)`**
- `norm_moireRotation`, `re_moireRotation`
- `relIndex_commonLattice_moireRotation`: the index `m² + mn + n²`
- `relIndex_commonLattice_moireRotation_dvd`: in general a divisor of it
- `commonLattice_thirty_degrees`: **at `30°` there is no common period**
- `norm_sub_rotate`, `moire_period`

## References
- J. M. B. Lopes dos Santos, N. M. R. Peres, A. H. Castro Neto, *Graphene Bilayer with a Twist:
  Electronic Structure*, Phys. Rev. Lett. **99**, 256802 (2007)
- S. Shallcross, S. Sharma, E. Kandelaki, O. A. Pankratov, *Electronic structure of turbostratic
  graphene*, Phys. Rev. B **81**, 165105 (2010)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.TwistedBilayer

open Complex
open scoped Real ComplexConjugate

/-- The sixth root of unity `ζ = e^{iπ/3} = 1/2 + (√3/2) i`. -/
noncomputable def zeta : ℂ := 1 / 2 + (√3 / 2 : ℝ) * I

theorem zeta_eq_exp : zeta = exp ((π / 3 : ℝ) * I) := by
  rw [zeta, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

theorem zeta_sq : zeta ^ 2 = zeta - 1 := by
  have h : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [zeta]
  push_cast
  linear_combination (I ^ 2 / 4) * h + (3 / 4 : ℂ) * I_sq

theorem conj_zeta : conj zeta = 1 - zeta := by
  simp only [zeta, map_add, map_mul, map_div₀, map_one, map_ofNat, conj_ofReal, conj_I]
  ring

theorem zeta_re : zeta.re = 1 / 2 := by simp [zeta]

theorem zeta_im : zeta.im = √3 / 2 := by simp [zeta]

/-- The number `a + bζ` of the coordinates `(a, b)`. -/
noncomputable def triCoord : ℤ × ℤ →+ ℂ where
  toFun p := p.1 + p.2 * zeta
  map_zero' := by simp
  map_add' p q := by
    push_cast [Prod.fst_add, Prod.snd_add]
    ring

theorem triCoord_apply (p : ℤ × ℤ) : triCoord p = p.1 + p.2 * zeta := rfl

theorem triCoord_injective : Function.Injective triCoord := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  have h3 : √3 / 2 ≠ 0 := by positivity
  have hi := congrArg im hp
  have hr := congrArg re hp
  simp only [triCoord_apply, add_im, add_re, mul_im, mul_re, intCast_re, intCast_im, zeta_im,
    zeta_re, zero_mul, add_zero, sub_zero, zero_add, zero_im, zero_re] at hi hr
  have b : p.2 = 0 := by exact_mod_cast (mul_eq_zero.1 hi).resolve_right h3
  rw [b, Int.cast_zero, zero_mul, add_zero] at hr
  exact Prod.ext (by exact_mod_cast hr) b

/-- The **triangular lattice** `ℤ + ℤζ`. -/
noncomputable def triLattice : AddSubgroup ℂ := triCoord.range

theorem mem_triLattice {z : ℂ} : z ∈ triLattice ↔ ∃ a b : ℤ, (a : ℂ) + b * zeta = z := by
  simp [triLattice, triCoord_apply, Prod.exists]

/-- The product in coordinates. -/
theorem mul_coord (a b c d : ℂ) : (a + b * zeta) * (c + d * zeta)
    = (a * c - b * d) + (a * d + b * c + b * d) * zeta := by
  linear_combination (b * d) * zeta_sq

/-- The lattice is closed under multiplication: it is the ring of Eisenstein integers. -/
theorem mul_mem_triLattice {z w : ℂ} (hz : z ∈ triLattice) (hw : w ∈ triLattice) :
    z * w ∈ triLattice := by
  obtain ⟨a, b, rfl⟩ := mem_triLattice.1 hz
  obtain ⟨c, d, rfl⟩ := mem_triLattice.1 hw
  refine mem_triLattice.2 ⟨a * c - b * d, a * d + b * c + b * d, ?_⟩
  push_cast
  rw [mul_coord]

/-- The points common to the lattice and the lattice turned by `R`. -/
noncomputable def commonLattice (R : ℂ) : AddSubgroup ℂ :=
  triLattice ⊓ triLattice.map (AddMonoidHom.mulLeft R)

theorem mem_commonLattice {R z : ℂ} :
    z ∈ commonLattice R ↔ z ∈ triLattice ∧ ∃ w ∈ triLattice, R * w = z := Iff.rfl

/-- `R ∈ ℚ(ζ)`. -/
def IsEisensteinRational (R : ℂ) : Prop := ∃ a b : ℚ, (a : ℂ) + b * zeta = R

private theorem isEisensteinRational_div {z w : ℂ} (hz : z ∈ triLattice) (hw : w ∈ triLattice)
    (h0 : w ≠ 0) : IsEisensteinRational (z / w) := by
  obtain ⟨a, b, rfl⟩ := mem_triLattice.1 hz
  obtain ⟨c, d, rfl⟩ := mem_triLattice.1 hw
  have norm : ((c : ℂ) + d * zeta) * conj ((c : ℂ) + d * zeta)
      = ((c ^ 2 + c * d + d ^ 2 : ℤ) : ℂ) := by
    rw [map_add, map_mul, map_intCast, map_intCast, conj_zeta]
    push_cast
    linear_combination (-(d : ℂ) ^ 2) * zeta_sq
  have N0 : ((c ^ 2 + c * d + d ^ 2 : ℤ) : ℂ) ≠ 0 := by
    rw [← norm]
    exact mul_ne_zero h0 ((map_ne_zero _).2 h0)
  refine ⟨(a * c + a * d + b * d : ℤ) / (c ^ 2 + c * d + d ^ 2 : ℤ),
    (b * c - a * d : ℤ) / (c ^ 2 + c * d + d ^ 2 : ℤ), ?_⟩
  rw [eq_div_iff h0]
  simp only [Rat.cast_div, Rat.cast_intCast]
  rw [div_mul_eq_mul_div, ← add_div, div_mul_eq_mul_div, div_eq_iff N0]
  push_cast
  linear_combination ((b : ℂ) * c * d - a * d ^ 2) * zeta_sq

/-- **Without `R ∈ ℚ(ζ)` the two lattices have only the origin in common.** -/
theorem commonLattice_eq_bot {R : ℂ} (h : ¬IsEisensteinRational R) : commonLattice R = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun z hz => ?_
  obtain ⟨hz, w, hw, rfl⟩ := mem_commonLattice.1 hz
  by_contra h0
  have w0 : w ≠ 0 := right_ne_zero_of_mul h0
  have := isEisensteinRational_div hz hw w0
  rw [mul_div_cancel_right₀ _ w0] at this
  exact h this

private theorem linearIndependent_one_zeta {c : ℂ} (hc : c ≠ 0) :
    LinearIndependent ℝ ![c, c * zeta] := by
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  have e : (s : ℂ) + t * zeta = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hc
    rw [← h]
    simp only [real_smul]
    ring
  have h3 : √3 / 2 ≠ 0 := by positivity
  have hi := congrArg im e
  have hr := congrArg re e
  simp only [add_im, add_re, mul_im, mul_re, ofReal_re, ofReal_im, zeta_im, zeta_re, zero_mul,
    add_zero, sub_zero, zero_add, zero_im, zero_re] at hi hr
  have t0 : t = 0 := (mul_eq_zero.1 hi).resolve_right h3
  rw [t0, zero_mul, add_zero] at hr
  exact ⟨hr, t0⟩

/-- **The pattern is periodic in two directions exactly if `R ∈ ℚ(ζ)`.** -/
theorem exists_linearIndependent_commonLattice_iff {R : ℂ} (hR : R ≠ 0) :
    (∃ z ∈ commonLattice R, ∃ w ∈ commonLattice R, LinearIndependent ℝ ![z, w])
      ↔ IsEisensteinRational R := by
  constructor
  · rintro ⟨z, hz, w, -, h⟩
    by_contra hr
    rw [commonLattice_eq_bot hr, AddSubgroup.mem_bot] at hz
    exact h.ne_zero 0 hz
  · rintro ⟨a, b, h⟩
    set N : ℕ := a.den * b.den with hN
    have N0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero a.den_nz b.den_nz)
    have mem : R * N ∈ triLattice := by
      refine mem_triLattice.2 ⟨a.num * b.den, b.num * a.den, ?_⟩
      have key : ∀ q : ℚ, (q : ℂ) * q.den = q.num := fun q => by
        rw [Rat.cast_def, div_mul_cancel₀]
        exact Nat.cast_ne_zero.2 q.den_nz
      rw [← h, hN]
      push_cast
      rw [← key a, ← key b]
      ring
    have zmem : zeta ∈ triLattice := mem_triLattice.2 ⟨0, 1, by simp⟩
    have nat : (N : ℂ) ∈ triLattice := mem_triLattice.2 ⟨N, 0, by simp⟩
    refine ⟨R * N, mem_commonLattice.2 ⟨mem, N, nat, rfl⟩, R * N * zeta,
      mem_commonLattice.2 ⟨mul_mem_triLattice mem zmem, N * zeta,
        mul_mem_triLattice nat zmem, (mul_assoc _ _ _).symm⟩,
      linearIndependent_one_zeta (mul_ne_zero hR N0)⟩

/-! ### The commensurate rotations -/

/-- The rotation `R = (m + nζ)/(n + mζ)`. -/
noncomputable def moireRotation (m n : ℤ) : ℂ := (m + n * zeta) / (n + m * zeta)

/-- The number `m² + mn + n²`. -/
def moireNorm (m n : ℤ) : ℤ := m ^ 2 + m * n + n ^ 2

theorem moireNorm_pos {m n : ℤ} (h : m ≠ 0 ∨ n ≠ 0) : 0 < moireNorm m n := by
  have key : 4 * moireNorm m n = (2 * m + n) ^ 2 + 3 * n ^ 2 := by
    unfold moireNorm
    ring
  rcases eq_or_ne n 0 with hn | hn
  · subst hn
    have hm : m ≠ 0 := h.resolve_right fun h => h rfl
    have := pow_two_pos_of_ne_zero (mul_ne_zero two_ne_zero hm)
    linarith
  · have := pow_two_pos_of_ne_zero hn
    nlinarith [sq_nonneg (2 * m + n)]

private theorem normSq_coord (m n : ℤ) : normSq (m + n * zeta) = (moireNorm m n : ℝ) := by
  have h : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, intCast_re, intCast_im, zeta_re,
    zeta_im, moireNorm]
  push_cast
  linear_combination ((n : ℝ) ^ 2 / 4) * h

private theorem coord_ne_zero {m n : ℤ} (h : m ≠ 0 ∨ n ≠ 0) : (m : ℂ) + n * zeta ≠ 0 := by
  rw [← normSq_pos, normSq_coord]
  exact_mod_cast moireNorm_pos h

private theorem moireNorm_swap (m n : ℤ) : moireNorm n m = moireNorm m n := by
  unfold moireNorm
  ring

/-- `R` is a rotation. -/
theorem norm_moireRotation {m n : ℤ} (h : m ≠ 0 ∨ n ≠ 0) : ‖moireRotation m n‖ = 1 := by
  have e : ‖(m : ℂ) + n * zeta‖ = ‖(n : ℂ) + m * zeta‖ := by
    rw [norm_def, norm_def, normSq_coord, normSq_coord, moireNorm_swap]
  rw [moireRotation, norm_div, e, div_self (norm_ne_zero_iff.2 (coord_ne_zero h.symm))]

/-- **The angle**: `cos θ = (m² + 4mn + n²) / (2 (m² + mn + n²))`. -/
theorem re_moireRotation {m n : ℤ} (h : m ≠ 0 ∨ n ≠ 0) :
    (moireRotation m n).re = (m ^ 2 + 4 * m * n + n ^ 2 : ℝ) / (2 * moireNorm m n) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have N0 : (moireNorm m n : ℝ) ≠ 0 := by exact_mod_cast (moireNorm_pos h).ne'
  rw [moireRotation, div_re, normSq_coord, moireNorm_swap]
  simp only [add_re, add_im, mul_re, mul_im, intCast_re, intCast_im, zeta_re, zeta_im]
  field_simp
  linear_combination ((m : ℝ) * n) * h3

/-- `(1, 2)`: `cos θ = 13/14`, that is `θ = 21.79°`. -/
example : (moireRotation 1 2).re = 13 / 14 := by
  rw [re_moireRotation (Or.inl one_ne_zero)]
  norm_num [moireNorm]

/-- `(31, 32)`: `cos θ = 5953/5954`, that is `θ ≈ 1.05°`, with `2977` cells. -/
example : (moireRotation 31 32).re = 5953 / 5954 ∧ moireNorm 31 32 = 2977 := by
  rw [re_moireRotation (Or.inl (by norm_num))]
  norm_num [moireNorm]

theorem isEisensteinRational_moireRotation {m n : ℤ} (h : m ≠ 0 ∨ n ≠ 0) :
    IsEisensteinRational (moireRotation m n) :=
  isEisensteinRational_div (mem_triLattice.2 ⟨m, n, rfl⟩) (mem_triLattice.2 ⟨n, m, rfl⟩)
    (coord_ne_zero h.symm)

/-- Multiplication by `m + nζ` in coordinates. -/
def mulCoord (m n : ℤ) : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ :=
  (m • LinearMap.fst ℤ ℤ ℤ - n • LinearMap.snd ℤ ℤ ℤ).prod
    (n • LinearMap.fst ℤ ℤ ℤ + (m + n) • LinearMap.snd ℤ ℤ ℤ)

private theorem triCoord_mulCoord (m n : ℤ) (p : ℤ × ℤ) :
    triCoord (mulCoord m n p) = (m + n * zeta) * triCoord p := by
  simp only [triCoord_apply, mulCoord, LinearMap.prod_apply, Function.prod_apply,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, smul_eq_mul, mul_coord]
  push_cast
  ring

private theorem index_range_mulCoord {m n : ℤ} (h : m ≠ 0 ∨ n ≠ 0) :
    (LinearMap.range (mulCoord m n)).toAddSubgroup.index = (moireNorm m n).natAbs := by
  have inj : Function.Injective (mulCoord m n) := fun p q hpq => by
    have e := congrArg triCoord hpq
    rw [triCoord_mulCoord, triCoord_mulCoord] at e
    exact triCoord_injective (mul_left_cancel₀ (coord_ne_zero h) e)
  rw [AddSubgroup.index_eq_natAbs_det (Module.Basis.finTwoProd ℤ)
    (LinearMap.range (mulCoord m n)).toAddSubgroup
    ((Module.Basis.finTwoProd ℤ).map (LinearEquiv.ofInjective (mulCoord m n) inj))]
  refine congrArg Int.natAbs ?_
  have col : ∀ i, (((Module.Basis.finTwoProd ℤ).map
        (LinearEquiv.ofInjective (mulCoord m n) inj) i : LinearMap.range (mulCoord m n)) : ℤ × ℤ)
      = mulCoord m n (Module.Basis.finTwoProd ℤ i) := fun i => by
    rw [Module.Basis.map_apply, LinearEquiv.ofInjective_apply]
  have e : (Module.Basis.finTwoProd ℤ).det (fun i =>
        (((Module.Basis.finTwoProd ℤ).map (LinearEquiv.ofInjective (mulCoord m n) inj) i :
          LinearMap.range (mulCoord m n)) : ℤ × ℤ)) = moireNorm m n := by
    simp only [col]
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp [Module.Basis.toMatrix_apply, mulCoord, moireNorm]
    ring
  exact e

/-- `(m + nζ) Λ` consists of common points. -/
private theorem range_mulCoord_le {m n : ℤ} (h : m ≠ 0 ∨ n ≠ 0) :
    (LinearMap.range (mulCoord m n)).toAddSubgroup
      ≤ (commonLattice (moireRotation m n)).comap triCoord := by
  rintro _ ⟨p, rfl⟩
  refine mem_commonLattice.2 ⟨⟨_, rfl⟩, (n + m * zeta) * triCoord p,
    mul_mem_triLattice (mem_triLattice.2 ⟨n, m, rfl⟩) ⟨p, rfl⟩, ?_⟩
  rw [triCoord_mulCoord, moireRotation, ← mul_assoc, div_mul_cancel₀]
  exact coord_ne_zero h.symm

/-- For coprime `m, n` with `3 ∤ m - n` there are no other common points. -/
private theorem comap_commonLattice_le {m n : ℤ} (hc : IsCoprime m n) (h3 : ¬(3 : ℤ) ∣ m - n)
    (h : m ≠ 0 ∨ n ≠ 0) :
    (commonLattice (moireRotation m n)).comap triCoord
      ≤ (LinearMap.range (mulCoord m n)).toAddSubgroup := by
  -- `m² + mn + n²` and `2m + n` are coprime
  have cop : IsCoprime (moireNorm m n) (2 * m + n) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
    have pZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    have d1 : (p : ℤ) ∣ moireNorm m n :=
      (Int.natCast_dvd_natCast.2 hpg).trans (Int.gcd_dvd_left _ _)
    have d2 : (p : ℤ) ∣ 2 * m + n :=
      (Int.natCast_dvd_natCast.2 hpg).trans (Int.gcd_dvd_right _ _)
    have d3 : (p : ℤ) ∣ 3 * n ^ 2 := by
      have e : 3 * n ^ 2 = 4 * moireNorm m n - (2 * m + n) * (2 * m + n) := by
        unfold moireNorm
        ring
      rw [e]
      exact dvd_sub (d1.mul_left 4) (d2.mul_left _)
    rcases pZ.dvd_or_dvd d3 with d | d
    · have p3 : (p : ℤ) = 3 := by
        have : p ∣ 3 := by exact_mod_cast d
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 this
        exact_mod_cast this
      rw [p3] at d2
      apply h3
      omega
    · have dn : (p : ℤ) ∣ n := pZ.dvd_of_dvd_pow d
      have d2m : (p : ℤ) ∣ 2 * m := (dvd_add_left dn).1 d2
      rcases pZ.dvd_or_dvd d2m with d4 | dm
      · have p2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast d4)
        subst p2
        have dmm : ((2 : ℕ) : ℤ) ∣ m * m := by
          have e : m * m = moireNorm m n - n * (m + n) := by
            unfold moireNorm
            ring
          rw [e]
          exact dvd_sub d1 (dn.mul_right _)
        exact pZ.not_isUnit (hc.isUnit_of_dvd' ((pZ.dvd_or_dvd dmm).elim id id) dn)
      · exact pZ.not_isUnit (hc.isUnit_of_dvd' dm dn)
  obtain ⟨u, v, huv⟩ := cop
  intro p hp
  obtain ⟨-, w, hw, e⟩ := mem_commonLattice.1 (show triCoord p ∈ commonLattice _ from hp)
  set α : ℂ := m + n * zeta with hα
  set β : ℂ := n + m * zeta with hβ
  have β0 : β ≠ 0 := coord_ne_zero h.symm
  have αc : conj α = (1 - zeta) * β := by
    rw [hα, hβ, map_add, map_mul, map_intCast, map_intCast, conj_zeta]
    linear_combination (m : ℂ) * zeta_sq
  have norm : α * conj α = (moireNorm m n : ℂ) := by
    rw [mul_conj, hα, normSq_coord]
    push_cast
    ring
  have trace : α + conj α = ((2 * m + n : ℤ) : ℂ) := by
    rw [hα, map_add, map_mul, map_intCast, map_intCast, conj_zeta]
    push_cast
    ring
  have bez : ((u : ℂ) * conj α + v) * α + (v : ℂ) * conj α = 1 := by
    have : (u : ℂ) * (moireNorm m n : ℂ) + v * ((2 * m + n : ℤ) : ℂ) = 1 := by exact_mod_cast huv
    rw [← norm, ← trace] at this
    linear_combination this
  have zw : triCoord p * β = α * w := by
    rw [← e, moireRotation, ← hα, ← hβ]
    field_simp
  -- so `z` is `α` times a lattice point
  have q : ((u : ℂ) * conj α + v) * triCoord p + (v : ℂ) * (1 - zeta) * w ∈ triLattice := by
    have int : ∀ k : ℤ, (k : ℂ) ∈ triLattice := fun k => mem_triLattice.2 ⟨k, 0, by simp⟩
    have one_sub : 1 - zeta ∈ triLattice := mem_triLattice.2 ⟨1, -1, by push_cast; ring⟩
    have αm : α ∈ triLattice := mem_triLattice.2 ⟨m, n, rfl⟩
    have αcm : conj α ∈ triLattice := by
      rw [αc]
      exact mul_mem_triLattice one_sub (mem_triLattice.2 ⟨n, m, rfl⟩)
    exact add_mem (mul_mem_triLattice (add_mem (mul_mem_triLattice (int u) αcm) (int v))
      ⟨p, rfl⟩) (mul_mem_triLattice (mul_mem_triLattice (int v) one_sub) hw)
  obtain ⟨r, hr⟩ := q
  refine ⟨r, triCoord_injective ?_⟩
  rw [triCoord_mulCoord, hr, ← hα]
  linear_combination (triCoord p) * bez - ((v : ℂ) * triCoord p) * αc
    - ((v : ℂ) * (1 - zeta)) * zw

/-- **The cell of the pattern**: for coprime `m, n` with `3 ∤ m - n` the common lattice has the
index `m² + mn + n²` in the triangular lattice. -/
theorem relIndex_commonLattice_moireRotation {m n : ℤ} (hc : IsCoprime m n)
    (h3 : ¬(3 : ℤ) ∣ m - n) :
    (commonLattice (moireRotation m n)).relIndex triLattice = (moireNorm m n).natAbs := by
  have h : m ≠ 0 ∨ n ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2] at h3
    exact h3 (by norm_num)
  rw [show triLattice = triCoord.range from rfl, ← AddSubgroup.index_comap,
    le_antisymm (comap_commonLattice_le hc h3 h) (range_mulCoord_le h), index_range_mulCoord h]

/-- In general the index divides `m² + mn + n²`. -/
theorem relIndex_commonLattice_moireRotation_dvd {m n : ℤ} (h : m ≠ 0 ∨ n ≠ 0) :
    (commonLattice (moireRotation m n)).relIndex triLattice ∣ (moireNorm m n).natAbs := by
  rw [show triLattice = triCoord.range from rfl, ← AddSubgroup.index_comap,
    ← index_range_mulCoord h]
  exact AddSubgroup.index_dvd_of_le (range_mulCoord_le h)

/-- `(1, 2)`: seven cells. -/
example : (commonLattice (moireRotation 1 2)).relIndex triLattice = 7 := by
  rw [relIndex_commonLattice_moireRotation isCoprime_one_left (by decide)]
  rfl

/-! ### Thirty degrees -/

/-- **At `30°` the two layers have no common period**: they form a quasicrystal. -/
theorem commonLattice_thirty_degrees : commonLattice (exp ((π / 6 : ℝ) * I)) = ⊥ := by
  refine commonLattice_eq_bot fun ⟨a, b, h⟩ => ?_
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_six, Real.sin_pi_div_six] at h
  have hi := congrArg im h
  simp only [add_im, mul_im, ratCast_re, ratCast_im, zeta_im, zeta_re, zero_mul, add_zero,
    ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, zero_add] at hi
  have h1 : √3 * b = 1 := by linear_combination 2 * hi
  have irr : Irrational √3 := by exact_mod_cast Nat.prime_three.irrational_sqrt
  refine irr ⟨b⁻¹, ?_⟩
  rw [Rat.cast_inv, ← eq_inv_of_mul_eq_one_left h1]

/-! ### The moiré period -/

/-- **The differences of the reciprocal vectors** have the length `2 |G| |sin (θ/2)|`. -/
theorem norm_sub_rotate (G : ℂ) (θ : ℝ) :
    ‖G - exp (θ * I) * G‖ = 2 * ‖G‖ * |Real.sin (θ / 2)| := by
  rw [show G - exp (θ * I) * G = -((exp (I * θ) - 1) * G) by rw [mul_comm I]; ring, norm_neg,
    norm_mul, norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  ring

/-- **The moiré period**: a wave whose wave vector is the difference `G - RG` of a reciprocal
vector and its rotation changes its phase by the phase of `G` over a lattice vector `z` if it is
shifted by `x = z / (1 - R̄)`. So `x` is a period, of the length `|z| / (2 |sin (θ/2)|)`. -/
theorem moire_period (G z : ℂ) {θ : ℝ} (h : Real.sin (θ / 2) ≠ 0) :
    let x := z / (1 - conj (exp (θ * I)))
    (conj (G - exp (θ * I) * G) * x).re = (conj G * z).re
      ∧ ‖x‖ = ‖z‖ / (2 * |Real.sin (θ / 2)|) := by
  intro x
  have len : ‖1 - conj (exp (θ * I))‖ = 2 * |Real.sin (θ / 2)| := by
    have := norm_sub_rotate 1 θ
    rw [mul_one, norm_one, mul_one] at this
    rw [← this, ← RCLike.norm_conj (1 - exp (θ * I)), map_sub, map_one]
  have ne : 1 - conj (exp (θ * I)) ≠ 0 := by
    rw [← norm_ne_zero_iff, len]
    exact mul_ne_zero two_ne_zero (abs_ne_zero.2 h)
  refine ⟨?_, by rw [norm_div, len]⟩
  rw [map_sub, map_mul]
  congr 1
  simp only [x]
  field_simp

end PhysicsMath.CondensedMatter.TwistedBilayer
