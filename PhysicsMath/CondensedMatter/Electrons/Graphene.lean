module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import PhysicsMath.CondensedMatter.ChernInsulators.TwoBand
public import PhysicsMath.CondensedMatter.Electrons.TwoOrbital

/-!
# Graphene: the honeycomb lattice

Carbon atoms on the honeycomb lattice, with two sites `A` and `B` per cell, and hopping `t`
between nearest neighbours. With the primitive vectors `a₁ = a (1, 0)` and `a₂ = a (1/2, √3/2)`
and `θᵢ = k·aᵢ`, the energies are `±t |f(θ)|`, `f = 1 + e^{iθ₁} + e^{iθ₂}`. The two bands touch
exactly at the two inequivalent points `K = (4π/(3a), 0)` and `K' = -K`, where the energy depends
linearly on the distance from the point: the electrons behave like massless Dirac fermions with the
speed `v = (√3/2) a |t|/ħ`. Different energies `±M` of the two sublattices open the gap `2|M|`.

## Physical assumptions
None beyond the description of the system: non-interacting electrons in the given hopping
Hamiltonian, one orbital per atom, real hopping between nearest neighbours only.

## Not covered
Spin, further neighbours, the density of states. For strain, edges, several layers and magnetic
fields see `GrapheneLayers/`, for two layers with a twist `TwistedBilayer/`.

## Main results
- `charpoly_graphene`: the spectrum of the finite crystal
- `structureFactor_eq_zero_iff`: the bands touch exactly at the points `K` and `K'`
- `norm_honeycombFactor_sub_dirac_le`: the Dirac Hamiltonian near these points
- `abs_grapheneEnergy_sub_dirac_le`: `E = √(M² + (ħv|q|)²) + O(|q|²)`
- `isLeast_grapheneGap`: the gap `2|M|`
- `chernNumber_graphene`: with real hopping the gapped bands have Chern number zero

## References
- P. R. Wallace, *The band theory of graphite*, Phys. Rev. **71**, 622 (1947)
- G. W. Semenoff, *Condensed-matter simulation of a three-dimensional anomaly*, Phys. Rev. Lett.
  **53**, 2449 (1984)
- A. H. Castro Neto, F. Guinea, N. M. R. Peres, K. S. Novoselov, A. K. Geim, *The electronic
  properties of graphene*, Rev. Mod. Phys. **81**, 109 (2009)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Electrons

open Matrix Complex Polynomial Set
open PhysicsMath.CondensedMatter.LatticeVibrations PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.ChernInsulators
open scoped Real ComplexConjugate

/-- The function `f = 1 + e^{iθ₁} + e^{iθ₂}` of the honeycomb lattice. -/
noncomputable def structureFactor (θ₁ θ₂ : ℝ) : ℂ := 1 + exp (θ₁ * I) + exp (θ₂ * I)

/-- The Hamiltonian of the honeycomb lattice of `N²` cells: `A` in the cell `x` is joined to `B`
in the cells `x`, `x + e₁` and `x + e₂`; the sublattices have the energies `M` and `-M`. -/
noncomputable def grapheneHamiltonian (N : ℕ) (t M : ℝ) :
    Matrix (Site 2 N × Fin 2) (Site 2 N × Fin 2) ℂ :=
  bipartiteHamiltonian M (fun _ : Fin 3 => t) ![0, step 0, step 1]

/-- **The bands of the finite crystal** are `±√(M² + |t f(2πκ/N)|²)`. -/
theorem charpoly_graphene (N : ℕ) [NeZero N] (t M : ℝ) :
    (grapheneHamiltonian N t M).charpoly
      = ∏ κ : Site 2 N,
        let E : ℂ := chiralEnergy M
          (t * structureFactor (2 * π * latticePoint κ 0) (2 * π * latticePoint κ 1))
        (X - C E) * (X + C E) := by
  rw [grapheneHamiltonian, charpoly_bipartite]
  refine Finset.prod_congr rfl fun κ _ => ?_
  have h : ∑ b : Fin 3, (t : ℂ) * planeWave κ ((![0, step 0, step 1] : Fin 3 → Site 2 N) b)
      = t * structureFactor (2 * π * latticePoint κ 0) (2 * π * latticePoint κ 1) := by
    have zero : planeWave κ 0 = 1 := by simp [planeWave]
    simp [Fin.sum_univ_three, zero, planeWave_step_eq_exp, structureFactor, mul_add]
  rw [h]

private theorem cos_sin_two_pi_div_three :
    Real.cos (2 * π / 3) = -(1 / 2) ∧ Real.sin (2 * π / 3) = √3 / 2 := by
  have h : 2 * π / 3 = π - π / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  exact ⟨rfl, rfl⟩

/-- `e^{±2πi/3} = -1/2 ± (√3/2) i`. -/
theorem exp_two_pi_div_three {s : ℝ} (hs : s = 1 ∨ s = -1) :
    exp ((s * (2 * π / 3) : ℝ) * I) = -(1 / 2) + s * (√3 / 2) * I := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  rcases hs with rfl | rfl
  · rw [one_mul, cos_sin_two_pi_div_three.1, cos_sin_two_pi_div_three.2]
    push_cast
    ring
  · rw [neg_one_mul, Real.cos_neg, Real.sin_neg, cos_sin_two_pi_div_three.1,
      cos_sin_two_pi_div_three.2]
    push_cast
    ring

private theorem exp_add_int_mul (x : ℝ) (m : ℤ) :
    exp ((x + 2 * π * m : ℝ) * I) = exp (x * I) := by
  have h : ((x + 2 * π * m : ℝ) : ℂ) * I = x * I + m * (2 * π * I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private theorem cos_sin_of_structureFactor_eq_zero {θ₁ θ₂ : ℝ}
    (h : structureFactor θ₁ θ₂ = 0) :
    Real.cos θ₁ = -(1 / 2) ∧ Real.cos θ₂ = -(1 / 2) ∧ Real.sin θ₂ = -Real.sin θ₁ := by
  have hr := congrArg re h
  have hi := congrArg im h
  simp only [structureFactor, add_re, add_im, one_re, one_im, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im, zero_re, zero_im, zero_add] at hr hi
  have s : Real.sin θ₂ = -Real.sin θ₁ := by linear_combination hi
  have c : Real.cos θ₂ = -1 - Real.cos θ₁ := by linear_combination hr
  have h1 : Real.cos θ₁ = -(1 / 2) := by
    have p := Real.sin_sq_add_cos_sq θ₂
    rw [s, c] at p
    linear_combination (1 / 2 : ℝ) * p - (1 / 2 : ℝ) * Real.sin_sq_add_cos_sq θ₁
  exact ⟨h1, by rw [c, h1]; ring, s⟩

/-- **The bands touch** exactly at the points `θ = ±(-2π/3, 2π/3)` modulo `2πℤ²`: these are the
points `K` and `K'`. -/
theorem structureFactor_eq_zero_iff (θ₁ θ₂ : ℝ) :
    structureFactor θ₁ θ₂ = 0 ↔ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ m n : ℤ,
      θ₁ = -s * (2 * π / 3) + 2 * π * m ∧ θ₂ = s * (2 * π / 3) + 2 * π * n := by
  constructor
  · intro h
    obtain ⟨c1, c2, s12⟩ := cos_sin_of_structureFactor_eq_zero h
    have angle : ∀ θ, Real.cos θ = -(1 / 2) → ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ m : ℤ,
        θ = s * (2 * π / 3) + 2 * π * m := by
      intro θ hθ
      rw [← cos_sin_two_pi_div_three.1, eq_comm, Real.cos_eq_cos_iff] at hθ
      obtain ⟨m, hm | hm⟩ := hθ
      · exact ⟨1, Or.inl rfl, m, by rw [hm]; ring⟩
      · exact ⟨-1, Or.inr rfl, m, by rw [hm]; ring⟩
    have sine : ∀ (s : ℝ) (m : ℤ), (s = 1 ∨ s = -1) →
        Real.sin (s * (2 * π / 3) + 2 * π * m) = s * (√3 / 2) := by
      intro s m hs
      rw [mul_comm (2 * π), Real.sin_add_int_mul_two_pi]
      rcases hs with rfl | rfl
      · rw [one_mul, one_mul, cos_sin_two_pi_div_three.2]
      · rw [neg_one_mul, neg_one_mul, Real.sin_neg, cos_sin_two_pi_div_three.2]
    obtain ⟨s, hs, n, hn⟩ := angle θ₂ c2
    obtain ⟨r, hr, m, hm⟩ := angle θ₁ c1
    have opposite : r = -s := by
      rw [hn, hm, sine s n hs, sine r m hr] at s12
      have h3 : √3 / 2 ≠ 0 := by positivity
      exact mul_right_cancel₀ h3 (by linear_combination s12)
    exact ⟨s, hs, m, n, by rw [hm, opposite], hn⟩
  · rintro ⟨s, hs, m, n, rfl, rfl⟩
    have hs' : -s = 1 ∨ -s = -1 := by
      rcases hs with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg 1)
    rw [structureFactor, exp_add_int_mul, exp_add_int_mul, exp_two_pi_div_three hs',
      exp_two_pi_div_three hs]
    push_cast
    ring

/-- `K` and `K'` are different points of the Brillouin zone. -/
theorem dirac_points_inequivalent (m : ℤ) : 2 * π / 3 ≠ -(2 * π / 3) + 2 * π * m := by
  intro h
  have h' : (2 : ℝ) = 3 * m := by
    have : 2 * π * (2 - 3 * m) = 0 := by linear_combination 3 * h
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (by positivity)
    · linear_combination h0
  have : (2 : ℤ) = 3 * m := by exact_mod_cast h'
  omega

/-- The function `f` at the wave vector `k` for the lattice constant `a`. -/
noncomputable def honeycombFactor (a : ℝ) (k : ℝ × ℝ) : ℂ :=
  structureFactor (a * k.1) (a * (k.1 / 2 + √3 / 2 * k.2))

/-- The point `K` (`s = 1`) or `K'` (`s = -1`). -/
noncomputable def diracPoint (a s : ℝ) : ℝ × ℝ := (s * (4 * π / (3 * a)), 0)

private theorem honeycombFactor_diracPoint_add {a s : ℝ} (ha : a ≠ 0) (hs : s = 1 ∨ s = -1)
    (q : ℝ × ℝ) :
    honeycombFactor a (diracPoint a s + q)
      = 1 + (-(1 / 2) - s * (√3 / 2) * I) * exp ((a * q.1 : ℝ) * I)
        + (-(1 / 2) + s * (√3 / 2) * I) * exp ((a * (q.1 / 2 + √3 / 2 * q.2) : ℝ) * I) := by
  have hs' : -s = 1 ∨ -s = -1 := by
    rcases hs with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg 1)
  have one : ∃ m : ℤ, a * (diracPoint a s + q).1 = (-s * (2 * π / 3) + 2 * π * m) + a * q.1 := by
    rcases hs with rfl | rfl
    · refine ⟨1, ?_⟩
      simp only [diracPoint, Prod.fst_add]
      field_simp
      push_cast
      ring
    · refine ⟨-1, ?_⟩
      simp only [diracPoint, Prod.fst_add]
      field_simp
      push_cast
      ring
  have two : a * ((diracPoint a s + q).1 / 2 + √3 / 2 * (diracPoint a s + q).2)
      = s * (2 * π / 3) + a * (q.1 / 2 + √3 / 2 * q.2) := by
    simp only [diracPoint, Prod.fst_add, Prod.snd_add, zero_add]
    field_simp
    ring
  obtain ⟨m, hm⟩ := one
  have split : ∀ x y : ℝ, exp ((x + y : ℝ) * I) = exp (x * I) * exp (y * I) := by
    intro x y
    rw [ofReal_add, add_mul, Complex.exp_add]
  rw [honeycombFactor, structureFactor, hm, two, split (-s * (2 * π / 3) + 2 * π * m),
    split (s * (2 * π / 3)), exp_add_int_mul, exp_two_pi_div_three hs',
    exp_two_pi_div_three hs]
  push_cast
  ring

/-- **The Dirac Hamiltonian**: near `K` and `K'` the function `f` is
`(√3/2) a e^{∓iπ/3} (±q_x - i q_y)` up to terms of second order. -/
theorem norm_honeycombFactor_sub_dirac_le {a s : ℝ} (ha : 0 < a) (hs : s = 1 ∨ s = -1)
    (q : ℝ × ℝ) (hq : a * √(q.1 ^ 2 + q.2 ^ 2) ≤ 1) :
    ‖honeycombFactor a (diracPoint a s + q)
        - (√3 / 2 * a : ℝ) * ((1 / 2 - s * (√3 / 2) * I) * (s * q.1 - I * q.2))‖
      ≤ 2 * a ^ 2 * (q.1 ^ 2 + q.2 ^ 2) := by
  set α := a * q.1 with hα
  set β := a * (q.1 / 2 + √3 / 2 * q.2) with hβ
  have h3 : (√3 : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have size : ∀ x : ℝ, x ^ 2 ≤ a ^ 2 * (q.1 ^ 2 + q.2 ^ 2) →
      ‖exp ((x : ℂ) * I) - 1 - x * I‖ ≤ a ^ 2 * (q.1 ^ 2 + q.2 ^ 2) := by
    intro x hx
    have norm : ‖(x : ℂ) * I‖ = |x| := by
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
    have one : |x| ≤ 1 := by
      refine le_trans (abs_le_of_sq_le_sq ?_ (by positivity)) hq
      rwa [mul_pow, Real.sq_sqrt (by positivity)]
    refine (norm_exp_sub_one_sub_id_le (norm.trans_le one)).trans ?_
    rwa [norm, sq_abs]
  have sizeα : α ^ 2 ≤ a ^ 2 * (q.1 ^ 2 + q.2 ^ 2) := by
    rw [hα, mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg a)
  have sizeβ : β ^ 2 ≤ a ^ 2 * (q.1 ^ 2 + q.2 ^ 2) := by
    rw [hβ, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)
    have h : q.1 ^ 2 + q.2 ^ 2 - (q.1 / 2 + √3 / 2 * q.2) ^ 2
        = (√3 / 2 * q.1 - q.2 / 2) ^ 2 := by
      linear_combination (-(q.1 ^ 2 + q.2 ^ 2) / 4) * h3'
    exact sub_nonneg.1 (h ▸ sq_nonneg _)
  have unit : ∀ r : ℝ, (r = 1 ∨ r = -1) → ‖-(1 / 2) + (r : ℂ) * (√3 / 2) * I‖ = 1 := by
    intro r hr
    rw [← exp_two_pi_div_three hr, norm_exp_ofReal_mul_I]
  have unit' : ‖-(1 / 2) - (s : ℂ) * (√3 / 2) * I‖ = 1 := by
    have h := unit (-s) (by
      rcases hs with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg 1))
    rwa [ofReal_neg, neg_mul, neg_mul, ← sub_eq_add_neg] at h
  have split : honeycombFactor a (diracPoint a s + q)
        - (√3 / 2 * a : ℝ) * ((1 / 2 - s * (√3 / 2) * I) * (s * q.1 - I * q.2))
      = (-(1 / 2) - s * (√3 / 2) * I) * (exp ((α : ℂ) * I) - 1 - α * I)
        + (-(1 / 2) + s * (√3 / 2) * I) * (exp ((β : ℂ) * I) - 1 - β * I) := by
    rw [honeycombFactor_diracPoint_add ha.ne' hs, ← hα, ← hβ, hα, hβ]
    push_cast
    linear_combination (-((s : ℂ) * (√3) * a * q.1) / 4) * I_sq
      + (I * a * q.1 * (√3 : ℂ) ^ 2 / 4) * hs2 + (I * a * q.1 / 4) * h3
  rw [split]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, unit', unit s hs, one_mul, one_mul]
  exact (add_le_add (size α sizeα) (size β sizeβ)).trans_eq (by ring)

/-- The upper band `E(k) = √(M² + |t f(k)|²)`; the lower one is `-E(k)`. -/
noncomputable def grapheneEnergy (a t M : ℝ) (k : ℝ × ℝ) : ℝ :=
  chiralEnergy M (t * honeycombFactor a k)

/-- The speed `v = (√3/2) a |t|/ħ` of the Dirac fermions. -/
noncomputable def diracVelocity (ħ a t : ℝ) : ℝ := √3 / 2 * a * |t| / ħ

theorem abs_chiralEnergy_sub_le (M : ℝ) (z w : ℂ) :
    |chiralEnergy M z - chiralEnergy M w| ≤ |‖z‖ - ‖w‖| := by
  have h : ∀ u : ℂ, chiralEnergy M u = ‖(M : ℂ) + (‖u‖ : ℝ) * I‖ := fun u => by
    rw [norm_add_mul_I, chiralEnergy]
  have diff : (M : ℂ) + (‖z‖ : ℝ) * I - ((M : ℂ) + (‖w‖ : ℝ) * I) = ((‖z‖ - ‖w‖ : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h, h]
  refine (abs_norm_sub_norm_le _ _).trans_eq ?_
  rw [diff, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]

/-- **Massless (or massive) Dirac fermions**: near `K` and `K'`,
`E = √(M² + (ħv|q|)²) + O(|q|²)`; for `M = 0` this is `ħv|q|`. -/
theorem abs_grapheneEnergy_sub_dirac_le {ħ a s : ℝ} (hħ : ħ ≠ 0) (ha : 0 < a)
    (hs : s = 1 ∨ s = -1) (t M : ℝ) (q : ℝ × ℝ) (hq : a * √(q.1 ^ 2 + q.2 ^ 2) ≤ 1) :
    |grapheneEnergy a t M (diracPoint a s + q)
        - √(M ^ 2 + (ħ * diracVelocity ħ a t * √(q.1 ^ 2 + q.2 ^ 2)) ^ 2)|
      ≤ 2 * |t| * a ^ 2 * (q.1 ^ 2 + q.2 ^ 2) := by
  set w : ℂ := (√3 / 2 * a : ℝ) * ((1 / 2 - s * (√3 / 2) * I) * (s * q.1 - I * q.2)) with hw
  have norm_w : ‖w‖ = √3 / 2 * a * √(q.1 ^ 2 + q.2 ^ 2) := by
    have phase : ‖1 / 2 - (s : ℂ) * (√3 / 2) * I‖ = 1 := by
      have h : (1 / 2 - (s : ℂ) * (√3 / 2) * I) = ((1 / 2 : ℝ) : ℂ) + (-s * (√3 / 2) : ℝ) * I := by
        push_cast
        ring
      have one : (1 / 2 : ℝ) ^ 2 + (-s * (√3 / 2)) ^ 2 = 1 := by
        have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
        linear_combination (√3 ^ 2 / 4) * hs2 + (1 / 4 : ℝ) * h3
      rw [h, norm_add_mul_I, one, Real.sqrt_one]
    have vector : ‖(s : ℂ) * q.1 - I * q.2‖ = √(q.1 ^ 2 + q.2 ^ 2) := by
      have h : (s : ℂ) * q.1 - I * q.2 = ((s * q.1 : ℝ) : ℂ) + (-q.2 : ℝ) * I := by
        push_cast
        ring
      have sq : (s * q.1) ^ 2 + (-q.2) ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
        rcases hs with rfl | rfl <;> ring
      rw [h, norm_add_mul_I, sq]
    rw [hw, norm_mul, norm_mul, phase, vector, one_mul, norm_real, Real.norm_of_nonneg
      (by positivity)]
  have dirac : √(M ^ 2 + (ħ * diracVelocity ħ a t * √(q.1 ^ 2 + q.2 ^ 2)) ^ 2)
      = chiralEnergy M (t * w) := by
    have h : ‖(t : ℂ) * w‖ = |t| * (√3 / 2 * a * √(q.1 ^ 2 + q.2 ^ 2)) := by
      rw [norm_mul, norm_real, Real.norm_eq_abs, norm_w]
    have h' : ħ * diracVelocity ħ a t * √(q.1 ^ 2 + q.2 ^ 2)
        = |t| * (√3 / 2 * a * √(q.1 ^ 2 + q.2 ^ 2)) := by
      rw [diracVelocity]
      field_simp
    rw [chiralEnergy, h, h']
  rw [dirac, grapheneEnergy]
  refine (abs_chiralEnergy_sub_le _ _ _).trans ((abs_norm_sub_norm_le _ _).trans ?_)
  rw [← mul_sub, norm_mul, norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (norm_honeycombFactor_sub_dirac_le ha hs q hq)
    (abs_nonneg t)).trans_eq (by ring)

/-- **The gap** between the bands `±√(M² + |t f|²)` is `2|M|`. -/
theorem isLeast_grapheneGap (t M : ℝ) :
    IsLeast (range fun θ : ℝ × ℝ => 2 * chiralEnergy M (t * structureFactor θ.1 θ.2))
      (2 * |M|) := by
  constructor
  · have h : structureFactor (-1 * (2 * π / 3)) (1 * (2 * π / 3)) = 0 :=
      (structureFactor_eq_zero_iff _ _).2 ⟨1, Or.inl rfl, 0, 0, by simp, by simp⟩
    refine ⟨(-1 * (2 * π / 3), 1 * (2 * π / 3)), ?_⟩
    simp only [h, mul_zero, (chiralEnergy_eq_abs_iff M 0).2 rfl]
  · rintro _ ⟨θ, rfl⟩
    exact mul_le_mul_of_nonneg_left (abs_le_chiralEnergy _ _) zero_le_two

/-- The vector `d(θ)` with `d·σ = [[M, t f], [t f̄, -M]]`. -/
noncomputable def grapheneVector (t M : ℝ) (θ : ℝ × ℝ) : Fin 3 → ℝ :=
  ![t * (1 + Real.cos θ.1 + Real.cos θ.2), -(t * (Real.sin θ.1 + Real.sin θ.2)), M]

/-- `d·σ` is the Bloch matrix of graphene. -/
theorem twoBandHamiltonian_grapheneVector (t M : ℝ) (θ : ℝ × ℝ) :
    twoBandHamiltonian (grapheneVector t M) θ
      = massiveChiral M (t * structureFactor θ.1 θ.2) := by
  have h : (t : ℂ) * structureFactor θ.1 θ.2
      = (t * (1 + Real.cos θ.1 + Real.cos θ.2) : ℝ)
        + (t * (Real.sin θ.1 + Real.sin θ.2) : ℝ) * I := by
    rw [structureFactor, exp_mul_I, exp_mul_I, ← ofReal_cos, ← ofReal_cos, ← ofReal_sin,
      ← ofReal_sin]
    push_cast
    ring
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoBandHamiltonian, sigmaDot_eq_of, massiveChiral, grapheneVector, map_add, map_mul,
      conj_ofReal]
  all_goals
    simp only [← ofReal_cos, ← ofReal_sin, conj_ofReal]
    ring

theorem isGappedTwoBand_graphene (t : ℝ) {M : ℝ} (hM : M ≠ 0) :
    IsGappedTwoBand (grapheneVector t M) where
  smooth i := by
    fin_cases i <;>
      simp only [grapheneVector, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val_zero,
        cons_val_one, cons_val] <;> fun_prop
  ne_zero θ h := hM (congrFun h 2)
  periodic_fst θ := by
    funext i
    fin_cases i <;> simp [grapheneVector]
  periodic_snd θ := by
    funext i
    fin_cases i <;> simp [grapheneVector]

/-- **With real hopping the gap opened by `±M` is topologically trivial**: the Chern number of the
lower band is zero. -/
theorem chernNumber_graphene (t : ℝ) {M : ℝ} (hM : M ≠ 0) :
    chernNumber (lowerBand (grapheneVector t M)) = 0 := by
  have third : ∀ θ, grapheneVector t M θ 2 = M := fun θ => by simp [grapheneVector]
  have large : ∀ θ, |M| ≤ dNorm (grapheneVector t M) θ := by
    intro θ
    rw [dNorm, ← Real.sqrt_sq_eq_abs, ← third θ]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum
      (f := fun i => grapheneVector t M θ i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 2))
  rcases lt_or_gt_of_ne hM with h | h
  · refine (isGappedTwoBand_graphene t hM).chernNumber_eq_zero_of_south fun θ => ?_
    have := large θ
    rw [abs_of_neg h] at this
    rw [third]
    linarith
  · refine (isGappedTwoBand_graphene t hM).chernNumber_eq_zero_of_north fun θ => ?_
    have := large θ
    rw [abs_of_pos h] at this
    rw [third]
    linarith

end PhysicsMath.CondensedMatter.Electrons
