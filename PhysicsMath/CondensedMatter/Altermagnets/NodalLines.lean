module

public import PhysicsMath.Mathematics.AntiperiodicZeros
public import PhysicsMath.Mathematics.RotationOddForms
public import PhysicsMath.CondensedMatter.Altermagnets.SpinSymmetry

/-!
# d-, g- and i-waves

Let the reversal of the spins combined with the rotation by `π/n` in the plane of the momenta be a
symmetry of a collinear magnet without spin-orbit coupling. Then the splitting of each level
changes its sign under this rotation. Hence on every circle around `Γ` it has a zero in every
sector of the angle `π/n`, at least `2n` nodal directions. Since the splitting is even in `k`
(real hoppings), `n` is even unless the splitting vanishes: there is no p-wave and no f-wave.

Near `Γ` the leading term of the splitting is a homogeneous polynomial in `(k_x, k_y)` with the
same two properties. Its degree is at least `n`, and for the degree `n` it is a combination of
`Re (k_x + i k_y)ⁿ` and `Im (k_x + i k_y)ⁿ`: the smallest degrees are `2` (d-wave), `4` (g-wave)
and `6` (i-wave).

Noncollinear magnets can have p-wave splitting; they are not treated.

## Physical assumptions
Inputs that describe the system: the two blocks of the Hamiltonian of `SpinSymmetry.lean`, their
symmetry under the rotation and the reality of the hoppings.

## Main definitions
- `rotAngle θ`, `circlePoint q φ`

## Main results
- `exists_nodal_directions`: **at least `2n` nodal directions** on every circle
- `even_of_splitting`: **`n` is even**
- `splitting_leading_term`: the leading term near `Γ` is odd under the rotation, and has even
  degree `m ≥ n`, with `n` even
- `isRotationOdd_binaryForm_iff` (`Mathematics/RotationOddForms.lean`): the forms of degree `n`

## References
- L. Šmejkal, J. Sinova, T. Jungwirth, *Beyond conventional ferromagnetism and antiferromagnetism:
  A phase with nonrelativistic spin and crystal rotation symmetry*, Phys. Rev. X **12**, 031042
  (2022)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Altermagnets

open Matrix Real Set Filter Function
open PhysicsMath.Mathematics
open scoped Topology ComplexConjugate

/-- The rotation of the plane of the momenta by the angle `θ`. -/
noncomputable def rotAngle (θ : ℝ) (k : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![cos θ * k 0 - sin θ * k 1, sin θ * k 0 + cos θ * k 1]

/-- The momentum of length `q` in the direction `φ`. -/
noncomputable def circlePoint (q φ : ℝ) : Fin 2 → ℝ := ![q * cos φ, q * sin φ]

theorem rotAngle_circlePoint (θ q φ : ℝ) :
    rotAngle θ (circlePoint q φ) = circlePoint q (φ + θ) := by
  ext j
  fin_cases j <;> simp [rotAngle, circlePoint, cos_add, sin_add] <;> ring

theorem circlePoint_add_pi (q φ : ℝ) : circlePoint q (φ + π) = -circlePoint q φ := by
  ext j
  fin_cases j <;> simp [circlePoint]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Hu Hd : (Fin 2 → ℝ) → Matrix ι ι ℂ}
  {hu : ∀ k, (Hu k).IsHermitian} {hd : ∀ k, (Hd k).IsHermitian}
  {U : (Fin 2 → ℝ) → unitaryGroup ι ℂ} {n : ℕ} {i : Fin (Fintype.card ι)}

section

variable (h : ∀ k, Hd k = U k * Hu (rotAngle (π / n) k) * star (U k : Matrix ι ι ℂ))
  (h2 : ∀ k, (Hu (rotAngle (π / n) (rotAngle (π / n) k))).charpoly = (Hu k).charpoly)
include h h2

private theorem antiperiodic_splitting (q : ℝ) :
    Antiperiodic (fun φ => splitting hu hd (circlePoint q φ) i) (π / n) := by
  intro φ
  dsimp only
  rw [← rotAngle_circlePoint]
  exact splitting_rotation h (h2 _) i

/-- **Nodal directions**: on every circle around `Γ` the splitting of each level has at least
`2n` zeros, one in every sector of the angle `π/n`. -/
theorem exists_nodal_directions (hn : n ≠ 0) (cu : Continuous Hu) (cd : Continuous Hd) (q : ℝ) :
    ∃ φ : Fin (2 * n) → ℝ, StrictMono φ ∧ (∀ j, φ j ∈ Ico 0 (2 * π))
      ∧ (∀ j, splitting hu hd (circlePoint q (φ j)) i = 0)
      ∧ ∀ j : Fin (2 * n), φ j ∈ Ico (j.val * (π / n)) (j.val * (π / n) + π / n) := by
  refine exists_strictMono_zeros ((continuous_splitting cu cd i).comp ?_) hn
    (antiperiodic_splitting h h2 q)
  refine continuous_pi fun j => ?_
  fin_cases j <;> simp only [circlePoint, Fin.zero_eta, Fin.mk_one, cons_val_zero, cons_val_one,
    cons_val_fin_one] <;> fun_prop

/-- **No p-wave and no f-wave**: with real hoppings, if the splitting is not zero somewhere on a
circle around `Γ`, then `n` is even. -/
theorem even_of_splitting (hn : n ≠ 0) {V W : (Fin 2 → ℝ) → unitaryGroup ι ℂ}
    (ru : ∀ k, Hu (-k) = V k * (Hu k).map (starRingEnd ℂ) * star (V k : Matrix ι ι ℂ))
    (rd : ∀ k, Hd (-k) = W k * (Hd k).map (starRingEnd ℂ) * star (W k : Matrix ι ι ℂ))
    {q : ℝ} (h0 : ∃ φ, splitting hu hd (circlePoint q φ) i ≠ 0) : Even n := by
  refine even_of_periodic_pi hn (antiperiodic_splitting h h2 q) (fun φ => ?_) h0
  rw [circlePoint_add_pi, splitting, splitting, level_neg_of_conj ru, level_neg_of_conj rd]

/-- **The leading term of the splitting near `Γ`**: if `E↑ - E↓` at `r k` divided by `rᵐ` tends to
a homogeneous polynomial `p(k)` of degree `m`, not zero, then `p` is odd under the rotation, `n`
and `m` are even, and `m ≥ n`. -/
theorem splitting_leading_term (hn : n ≠ 0) {V W : (Fin 2 → ℝ) → unitaryGroup ι ℂ}
    (ru : ∀ k, Hu (-k) = V k * (Hu k).map (starRingEnd ℂ) * star (V k : Matrix ι ι ℂ))
    (rd : ∀ k, Hd (-k) = W k * (Hd k).map (starRingEnd ℂ) * star (W k : Matrix ι ι ℂ))
    {m : ℕ} {c : ℕ → ℝ}
    (lim : ∀ x y, Tendsto (fun r => splitting hu hd (r • ![x, y]) i / r ^ m) (𝓝[>] 0)
      (𝓝 (binaryForm m c x y)))
    (h0 : ∃ x y, binaryForm m c x y ≠ 0) :
    IsRotationOdd n (binaryForm m c) ∧ Even n ∧ Even m ∧ n ≤ m := by
  have odd : IsRotationOdd n (binaryForm m c) := by
    intro x y
    refine tendsto_nhds_unique (lim _ _) ((lim x y).neg.congr fun r => ?_)
    have e : r • ![cos (π / n) * x - sin (π / n) * y, sin (π / n) * x + cos (π / n) * y]
        = rotAngle (π / n) (r • ![x, y]) := by
      ext j
      fin_cases j <;> simp [rotAngle] <;> ring
    rw [e, splitting_rotation h (h2 _), neg_div]
  have even : ∀ x y, binaryForm m c (-1 * x) (-1 * y) = binaryForm m c x y := by
    intro x y
    refine tendsto_nhds_unique (lim _ _) ((lim x y).congr fun r => ?_)
    have e : r • ![-1 * x, -1 * y] = -(r • ![x, y]) := by
      ext j
      fin_cases j <;> simp
    rw [e, splitting, splitting, level_neg_of_conj ru, level_neg_of_conj rd]
  have hm : Even m := by
    obtain ⟨x, y, hxy⟩ := h0
    have e := even x y
    rw [binaryForm_mul] at e
    exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).1
      (mul_right_cancel₀ hxy (e.trans (one_mul _).symm))
  obtain ⟨hnm, hp⟩ := le_and_even_of_isRotationOdd hn odd h0
  exact ⟨odd, (Nat.even_sub hnm).1 hp |>.1 hm, hm, hnm⟩

end

end PhysicsMath.CondensedMatter.Altermagnets
