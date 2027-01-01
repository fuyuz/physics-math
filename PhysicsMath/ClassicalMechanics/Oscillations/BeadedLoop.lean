module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import PhysicsMath.Mathematics.IsotropicRayleigh

/-!
# Two vibrations of a closed loop with beads

`N` point masses `m i` are joined to a closed loop by springs with the stiffnesses `c i`; the
displacements `x i` along one direction obey Newton's second law with the forces
`c i (x (i+1) - x i) - c (i-1) (x i - x (i-1))`. The transverse vibrations of a light string under
the tension `τ` with beads at the distances `h i` are the same system with `c i = τ / h i`. For two
independent vibrations with the angular frequencies `ω₁, ω₂ ≠ 0`

  **`(ω₁² + ω₂²) · ∑ m i · ∑ 1/c i ≥ 54`**,

for every number of beads and every distribution of masses and stiffnesses. For three equal masses
and three equal springs this is an equality. For a string with the length `L` and the total mass
`M` it is `ω₁² + ω₂² ≥ 54 τ / (M L)`.

The displacements of the two vibrations, orthogonal with respect to the masses, are the two
coordinates of a closed polygon, which is at least as long as an equilateral triangle
(`Mathematics/IsotropicRayleigh.lean`). For a string with fixed ends, bounds of this kind for single
frequencies are due to Kreĭn.

## Physical assumptions
Newton's second law with the forces above; masses and stiffnesses are positive inputs. The loop has
no other forces: a uniform displacement is a motion without restoring force.

## Main definitions
- `BeadedLoop N`, `BeadedLoop.force`, `BeadedLoop.SolvesNewton`, `BeadedLoop.IsVibration`

## Main results
- `BeadedLoop.isVibration_iff`: the equation for the amplitudes
- `BeadedLoop.fiftyFour_le`: **the bound for two vibrations**
- `BeadedLoop.exists_equality`: **equality for three equal masses and springs**

## References
- M. G. Kreĭn, *On certain problems on the maximum and minimum of characteristic values and on the
  Lyapunov zones of stability*, Amer. Math. Soc. Transl. (2) **1**, 163 (1955)
- K. Fan, *On a theorem of Weyl concerning eigenvalues of linear transformations I*, Proc. Natl.
  Acad. Sci. USA **35**, 652 (1949)
-/

@[expose] public section

open Finset PhysicsMath.Mathematics

namespace PhysicsMath.ClassicalMechanics.Oscillations

/-- A closed loop of `N` point masses joined by springs. -/
structure BeadedLoop (N : ℕ) where
  /-- The mass of the bead `i`. -/
  mass : ZMod N → ℝ
  /-- The stiffness of the spring between the beads `i` and `i + 1`. -/
  stiffness : ZMod N → ℝ
  mass_pos : ∀ i, 0 < mass i
  stiffness_pos : ∀ i, 0 < stiffness i

namespace BeadedLoop

variable {N : ℕ} (S : BeadedLoop N)

/-- The force of the two springs on the bead `i`. -/
def force (x : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  S.stiffness i * (x (i + 1) - x i) - S.stiffness (i - 1) * (x i - x (i - 1))

/-- **Newton's second law** for the displacements `x t i`. -/
def SolvesNewton (x : ℝ → ZMod N → ℝ) : Prop :=
  ∃ u : ℝ → ZMod N → ℝ, ∀ t i, HasDerivAt (fun s => x s i) (u t i) t
    ∧ HasDerivAt (fun s => S.mass i * u s i) (S.force (x t) i) t

/-- A **vibration** with the amplitudes `X ≠ 0` and the angular frequency `ω`: the displacements
`cos (ω t) X i` solve Newton's second law. -/
structure IsVibration (ω : ℝ) (X : ZMod N → ℝ) : Prop where
  ne_zero : X ≠ 0
  solves : S.SolvesNewton fun t i => Real.cos (ω * t) * X i

/-- **The equation for the amplitudes** of a vibration. -/
theorem isVibration_iff {ω : ℝ} {X : ZMod N → ℝ} :
    S.IsVibration ω X ↔ X ≠ 0 ∧ ∀ i, S.force X i = -(ω ^ 2 * (S.mass i * X i)) := by
  have hcos : ∀ t, HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t := fun t =>
    (((hasDerivAt_id t).const_mul ω).cos).congr_deriv (by simp)
  have hsin : ∀ t, HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * t) * ω) t := fun t =>
    (((hasDerivAt_id t).const_mul ω).sin).congr_deriv (by simp)
  have hforce : ∀ (a : ℝ) (i : ZMod N), S.force (fun j => a * X j) i = a * S.force X i :=
    fun a i => by
      simp only [force]
      ring
  refine ⟨fun h => ⟨h.ne_zero, fun i => ?_⟩, fun h => ⟨h.1, fun t i =>
    -Real.sin (ω * t) * ω * X i, fun t i => ⟨(hcos t).mul_const _, ?_⟩⟩⟩
  · obtain ⟨u, hu⟩ := h.solves
    have h1 : (fun s => S.mass i * u s i) = fun s => S.mass i * (-Real.sin (ω * s) * ω * X i) :=
      funext fun s => by rw [(hu s i).1.unique ((hcos s).mul_const (X i))]
    have h2 := (hu 0 i).2
    rw [h1, hforce] at h2
    have h3 := h2.unique ((((hsin 0).neg.mul_const ω).mul_const (X i)).const_mul (S.mass i))
    rw [mul_zero, Real.cos_zero, one_mul] at h3
    rw [h3]
    ring
  · rw [hforce, h.2 i]
    exact ((((hsin t).neg.mul_const ω).mul_const (X i)).const_mul (S.mass i)).congr_deriv (by ring)

variable [NeZero N] {S} {ω ω' : ℝ} {X Y : ZMod N → ℝ}

/-- The sum of the equations for the amplitudes, multiplied by `Z`: `ω² ∑ m X Z = ∑ c ΔX ΔZ`. -/
theorem IsVibration.sum_mul (h : S.IsVibration ω X) (Z : ZMod N → ℝ) :
    ω ^ 2 * ∑ i, S.mass i * (X i * Z i)
      = ∑ i, S.stiffness i * ((X (i + 1) - X i) * (Z (i + 1) - Z i)) := by
  have h1 : ∀ i, ω ^ 2 * (S.mass i * (X i * Z i))
      = S.stiffness (i - 1) * (X i - X (i - 1)) * Z i
        - S.stiffness i * (X (i + 1) - X i) * Z i := fun i => by
    have h2 := (S.isVibration_iff.1 h).2 i
    rw [force] at h2
    linear_combination Z i * h2
  rw [mul_sum, sum_congr rfl fun i _ => h1 i, sum_sub_distrib,
    ← sum_cyclic_succ fun i => S.stiffness (i - 1) * (X i - X (i - 1)) * Z i, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by
    rw [add_sub_cancel_right]
    ring

/-- The centre of mass is at rest in a vibration with `ω ≠ 0`. -/
theorem IsVibration.sum_eq_zero (h : S.IsVibration ω X) (hω : ω ≠ 0) :
    ∑ i, S.mass i * X i = 0 := by
  have h1 := h.sum_mul fun _ => 1
  simp only [mul_one, sub_self, mul_zero, sum_const_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 hω)

/-- The sum of the masses times the squares of the amplitudes of a vibration is positive. -/
theorem IsVibration.sum_sq_pos (h : S.IsVibration ω X) : 0 < ∑ i, S.mass i * X i ^ 2 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h.ne_zero
  exact sum_pos' (fun i _ => mul_nonneg (S.mass_pos i).le (sq_nonneg _))
    ⟨k, mem_univ k, mul_pos (S.mass_pos k) (by positivity [show X k ≠ 0 from hk])⟩

/-- The bound for two vibrations that are orthogonal with respect to the masses. -/
private theorem fiftyFour_le_of_orthogonal (h : S.IsVibration ω X) (h' : S.IsVibration ω' Y)
    (hω : ω ≠ 0) (hω' : ω' ≠ 0) (hXY : ∑ i, S.mass i * (X i * Y i) = 0) :
    54 ≤ (ω ^ 2 + ω' ^ 2) * (∑ i, S.mass i) * ∑ i, (S.stiffness i)⁻¹ := by
  have hM : 0 < ∑ i, S.mass i := sum_pos (fun i _ => S.mass_pos i) univ_nonempty
  have hdiv : ∀ f : ZMod N → ℝ, ∑ i, S.mass i / (∑ i, S.mass i) * f i
      = (∑ i, S.mass i * f i) / ∑ i, S.mass i := fun f => by
    rw [sum_div]
    exact sum_congr rfl fun i _ => by ring
  have key : ∀ {ω : ℝ} {X : ZMod N → ℝ}, S.IsVibration ω X →
      (∑ i, S.stiffness i * (X (i + 1) - X i) ^ 2)
        / ((∑ i, S.mass i * X i ^ 2) / ∑ i, S.mass i) = ω ^ 2 * ∑ i, S.mass i := fun {ω X} h => by
    have h1 := h.sum_mul X
    have h2 := h.sum_sq_pos
    simp only [← pow_two] at h1
    rw [← h1]
    field_simp
  have h1 := fiftyFour_le_rayleigh_add_mul (μ := fun i => S.mass i / ∑ i, S.mass i) (X := X)
    (Y := Y) (fun i => (div_pos (S.mass_pos i) hM).le) (by rw [← sum_div, div_self hM.ne'])
    S.stiffness_pos (by rw [hdiv, h.sum_eq_zero hω, zero_div])
    (by rw [hdiv, h'.sum_eq_zero hω', zero_div]) (by rw [hdiv fun i => X i * Y i, hXY, zero_div])
    (by rw [hdiv fun i => X i ^ 2]; exact div_pos h.sum_sq_pos hM)
    (by rw [hdiv fun i => Y i ^ 2]; exact div_pos h'.sum_sq_pos hM)
  rwa [hdiv fun i => X i ^ 2, hdiv fun i => Y i ^ 2, key h, key h', ← add_mul] at h1

/-- **The bound for two vibrations of a closed loop**: `(ω² + ω'²) ∑ m ∑ 1/c ≥ 54` for two linearly
independent vibrations with the frequencies `ω, ω' ≠ 0`, which may be equal. -/
theorem fiftyFour_le (h : S.IsVibration ω X) (h' : S.IsVibration ω' Y) (hω : ω ≠ 0) (hω' : ω' ≠ 0)
    (hind : LinearIndependent ℝ ![X, Y]) :
    54 ≤ (ω ^ 2 + ω' ^ 2) * (∑ i, S.mass i) * ∑ i, (S.stiffness i)⁻¹ := by
  have h1 := h.sum_mul Y
  have h2 := h'.sum_mul X
  have h3 : ∑ i, S.stiffness i * ((X (i + 1) - X i) * (Y (i + 1) - Y i))
      = ∑ i, S.stiffness i * ((Y (i + 1) - Y i) * (X (i + 1) - X i)) :=
    sum_congr rfl fun i _ => by ring
  have h4 : ∑ i, S.mass i * (Y i * X i) = ∑ i, S.mass i * (X i * Y i) :=
    sum_congr rfl fun i _ => by ring
  rcases eq_or_ne (ω ^ 2) (ω' ^ 2) with he | he
  · -- equal frequencies: a linear combination is orthogonal to `X`
    set t := (∑ i, S.mass i * (X i * Y i)) / ∑ i, S.mass i * X i ^ 2 with ht
    have hX := h.sum_sq_pos
    have h5 : S.IsVibration ω' fun i => Y i - t * X i := by
      refine S.isVibration_iff.2 ⟨fun h0 => ?_, fun i => ?_⟩
      · have h6 := LinearIndependent.pair_iff.1 hind (-t) 1 (by
          funext i
          have := congrFun h0 i
          simp only [Pi.zero_apply] at this
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          linarith)
        exact one_ne_zero h6.2
      · have h6 := (S.isVibration_iff.1 h).2 i
        have h7 := (S.isVibration_iff.1 h').2 i
        rw [he] at h6
        simp only [force] at h6 h7 ⊢
        linear_combination h7 - t * h6
    refine fiftyFour_le_of_orthogonal h h5 hω hω' ?_
    have h6 : ∀ i, S.mass i * (X i * (Y i - t * X i))
        = S.mass i * (X i * Y i) - t * (S.mass i * X i ^ 2) := fun i => by ring
    rw [sum_congr rfl fun i _ => h6 i, sum_sub_distrib, ← mul_sum, ht, div_mul_cancel₀ _ hX.ne',
      sub_self]
  · refine fiftyFour_le_of_orthogonal h h' hω hω' ?_
    have h5 : (ω ^ 2 - ω' ^ 2) * ∑ i, S.mass i * (X i * Y i) = 0 := by
      rw [h4] at h2
      linear_combination h1 - h2 + h3
    exact (mul_eq_zero.1 h5).resolve_left (sub_ne_zero.2 he)

/-- **Equality for three equal masses and three equal springs**: with `ω² = 3c/m` there are two
independent vibrations, and `(ω² + ω²) ∑ m ∑ 1/c = 54`. -/
theorem exists_equality {m c : ℝ} (hm : 0 < m) (hc : 0 < c) :
    ∃ (S : BeadedLoop 3) (ω : ℝ) (X Y : ZMod 3 → ℝ), S.mass = (fun _ => m)
      ∧ S.stiffness = (fun _ => c) ∧ ω ≠ 0 ∧ S.IsVibration ω X ∧ S.IsVibration ω Y
      ∧ LinearIndependent ℝ ![X, Y]
      ∧ (ω ^ 2 + ω ^ 2) * (∑ i, S.mass i) * ∑ i, (S.stiffness i)⁻¹ = 54 := by
  have hω : √(3 * c / m) ^ 2 = 3 * c / m := Real.sq_sqrt (by positivity)
  have hidx : (0 : ZMod 3) + 1 = 1 ∧ (1 : ZMod 3) + 1 = 2 ∧ (2 : ZMod 3) + 1 = 0
    ∧ (0 : ZMod 3) - 1 = 2 ∧ (1 : ZMod 3) - 1 = 0 ∧ (2 : ZMod 3) - 1 = 1 := by decide
  obtain ⟨i0, i1, i2, i3, i4, i5⟩ := hidx
  have hv : ∀ X : ZMod 3 → ℝ, X ≠ 0 → X 0 + X 1 + X 2 = 0 →
      (⟨fun _ => m, fun _ => c, fun _ => hm, fun _ => hc⟩ : BeadedLoop 3).IsVibration
        (√(3 * c / m)) X := fun X h0 hX => by
    refine (isVibration_iff _).2 ⟨h0, fun i => ?_⟩
    rw [hω]
    simp only [force]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
      revert i
      decide
    rcases hi with rfl | rfl | rfl
    · rw [i0, i3]
      field_simp
      linear_combination hX
    · rw [i1, i4]
      field_simp
      linear_combination hX
    · rw [i2, i5]
      field_simp
      linear_combination hX
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  refine ⟨⟨fun _ => m, fun _ => c, fun _ => hm, fun _ => hc⟩, √(3 * c / m),
    fun i => if i = 0 then 1 else if i = 1 then -1 else 0,
    fun i => if i = 0 then 1 else if i = 1 then 1 else -2, rfl, rfl,
    (Real.sqrt_pos.2 (by positivity)).ne', hv _ (fun h => ?_) ?_, hv _ (fun h => ?_) ?_, ?_, ?_⟩
  · simpa using congrFun h 0
  · norm_num [h10, h20, h21]
  · simpa using congrFun h 0
  · norm_num [h10, h20, h21]
  · refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have h0 : s + t = 0 := by simpa using congrFun h 0
    have h1 : -s + t = 0 := by simpa [h10] using congrFun h 1
    constructor <;> linarith
  · simp only [hω, sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp
    norm_num

end BeadedLoop

end PhysicsMath.ClassicalMechanics.Oscillations
